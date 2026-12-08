from pathlib import Path
HERE=Path(__file__).resolve().parent
source=(HERE/'compile.py').read_text()
source=source.replace("str(HERE/'build'),", "str(HERE/'build'),str(HERE/'arc24-prune-checkpoint'),str(REPO/'.oma/erdos64-round8/theory/optimization/build'),")
source=source.replace("start=time.monotonic();limit=", "usage_before=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.monotonic();limit=")
source=source.replace("'maxrss_raw':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,", "'maxrss_raw':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'child_user_seconds':resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime-usage_before.ru_utime,'child_system_seconds':resource.getrusage(resource.RUSAGE_CHILDREN).ru_stime-usage_before.ru_stime,'driver_sha256':digest(Path(__file__)),")
exec(compile(source,str(__file__),'exec'),globals())
