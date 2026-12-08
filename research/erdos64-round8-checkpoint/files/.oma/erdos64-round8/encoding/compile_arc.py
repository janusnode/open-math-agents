from pathlib import Path
HERE=Path(__file__).resolve().parent
source=(HERE/'compile.py').read_text()
source=source.replace("str(HERE/'build'),", "str(HERE/'build'),str(REPO/'.oma/erdos64-round8/theory/optimization/build'),")
exec(compile(source,str(__file__),'exec'),globals())
