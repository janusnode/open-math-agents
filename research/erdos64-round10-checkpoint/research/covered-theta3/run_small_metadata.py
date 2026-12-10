from pathlib import Path
import json,subprocess,sys
h=Path(__file__).resolve().parent
mods=json.loads((h/'SMALL-METADATA-QUEUE.json').read_text())
raise SystemExit(subprocess.call([sys.executable,str(h/'compile_small.py'),*mods]))
