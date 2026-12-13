import DuoVerify22
import DuoTransport22
import DuoSafety22
namespace TwentyTwo.Double

theorem spectrum : Spectrum := by
  intro k w o
  by_cases h : Relevant k w
  · exact .inr h
  left
  intro i
  simpa [rot] using ((o.rotated i).periodAtZero Cert.all Cert.no001
    (fun hh => h hh.rotateBack)).symm

#print axioms spectrum
end TwentyTwo.Double
