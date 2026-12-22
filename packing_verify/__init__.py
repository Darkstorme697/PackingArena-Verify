"""Packing Arena verifier: exact checks of packing certificates, record files and
deposits.

    python -m packing_verify data/records          check every record file
    python -m packing_verify my_submission.json    check one file
    python -m packing_verify --json FILE...        machine-readable report
"""

from .deposits import check_contribution, outcome
from .numbers import FIELDS, evaluate
from .records import check_families, check_record, check_submission
from .verify import check_certificate

__version__ = "1.0.0"

__all__ = ["FIELDS", "evaluate", "check_certificate", "check_record", "check_submission", "check_contribution", "check_families", "outcome",
           "__version__"]
