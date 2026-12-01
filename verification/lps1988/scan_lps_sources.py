"""Count proof placeholders or axiom declarations in Lean sources outside comments/strings."""
from pathlib import Path
import re
import sys
import zipfile
rx = re.compile(r'(?<![\w\x27])(?:sorry|admit|axiom)(?![\w\x27])')
def lean_code(text):
    i = 0
    chunk = 0
    output = []
    length = len(text)
    markers = re.compile(r'--|/-|"')
    while m := markers.search(text, i):
        i = m.start()
        output.append(text[chunk:i])
        if text.startswith("--", i):
            j = text.find("\n", i+2)
            i = length if j < 0 else j
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while depth and i < length:
                a, b = text.find("/-",i), text.find("-/",i)
                if b<0:
                    i=length
                elif a>=0 and a<b:
                    depth+=1; i=a+2
                else:
                    depth-=1; i=b+2
        else:
            i += 1
            while i < length:
                if text[i] == '"':
                    i += 1
                    break
                i += 2 if text[i]=='\\' else 1
        output.append(" ")
        chunk = i
    output.append(text[chunk:])
    return "".join(output)
if __name__=="__main__":
    n=0; found=[]
    with zipfile.ZipFile(sys.argv[1]) as z:
        for f in z.namelist():
            if f.endswith(".lean") and "/verification/" not in f:
                n+=1
                hits=rx.findall(lean_code(z.read(f).decode()))
                if hits:
                    found.append((f,hits))
    print("files",n,"hits",len(found)); print(found[:20])
