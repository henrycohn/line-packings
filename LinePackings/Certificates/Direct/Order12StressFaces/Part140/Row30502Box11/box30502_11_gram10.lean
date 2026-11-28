module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

/-! # Gram checks for row 30502 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram9_left.bind (run row30502Orientation.signs 29 0x32b8b32032b8b32032b8b26580b2b682b082b05182b0b680b280b160b320b051b160b680b051b160b082b051b086b165b065b685856060528520))).map Grid.toRows)
private def box30502_11_gram10_run0 : Option (Grid 12) := box30502_11_gram10_run0Rows.map Grid.ofRows
private theorem box30502_11_gram10_run0_eq : (box30502_11_gram9_left.bind (run row30502Orientation.signs 29 0x32b8b32032b8b32032b8b26580b2b682b082b05182b0b680b280b160b320b051b160b680b051b160b082b051b086b165b065b685856060528520)) = box30502_11_gram10_run0 := by decide +kernel

private theorem box30502_11_gram10_run : box30502_11_gram9_left.bind (run row30502Orientation.signs 29 0x32b8b32032b8b32032b8b26580b2b682b082b05182b0b680b280b160b320b051b160b680b051b160b082b051b086b165b065b685856060528520) = box30502_11_gram10_run0 :=
  box30502_11_gram10_run0_eq

private def box30502_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram10_run0 0 0 0 5 (150515389589064) false).map Grid.toRows)
private def box30502_11_gram10_left : Option (Grid 12) := box30502_11_gram10_leftRows.map Grid.ofRows
private theorem box30502_11_gram10_left_eq : splitChild? row30502Orientation.signs box30502_11_gram10_run0 0 0 0 5 (150515389589064) false = box30502_11_gram10_left := by decide +kernel

private def box30502_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram10_run0 0 0 0 5 (150515389589064) true).map Grid.toRows)
private def box30502_11_gram10_right : Option (Grid 12) := box30502_11_gram10_rightRows.map Grid.ofRows
private theorem box30502_11_gram10_right_eq : splitChild? row30502Orientation.signs box30502_11_gram10_run0 0 0 0 5 (150515389589064) true = box30502_11_gram10_right := by decide +kernel

private def box30502_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram10_left.bind (run row30502Orientation.signs 32 0xb382b28032808230b32032b88093986380b2b0826381b28081608230b320312063b832b881b59075b265826580b2b682b08290527032b05182b085602150b320))).map Grid.toRows)
private def box30502_11_gram11_run0 : Option (Grid 12) := box30502_11_gram11_run0Rows.map Grid.ofRows
private theorem box30502_11_gram11_run0_eq : (box30502_11_gram10_left.bind (run row30502Orientation.signs 32 0xb382b28032808230b32032b88093986380b2b0826381b28081608230b320312063b832b881b59075b265826580b2b682b08290527032b05182b085602150b320)) = box30502_11_gram11_run0 := by decide +kernel

private theorem box30502_11_gram11_run : box30502_11_gram10_left.bind (run row30502Orientation.signs 32 0xb382b28032808230b32032b88093986380b2b0826381b28081608230b320312063b832b881b59075b265826580b2b682b08290527032b05182b085602150b320) = box30502_11_gram11_run0 :=
  box30502_11_gram11_run0_eq

def box30502_11_gram11 : Tree 12 := .close 32 0xb382b28032808230b32032b88093986380b2b0826381b28081608230b320312063b832b881b59075b265826580b2b682b08290527032b05182b085602150b320
private theorem box30502_11_gram11_checked : box30502_11_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram11_run (by decide +kernel)

private def box30502_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram10_right.bind (run row30502Orientation.signs 32 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2b082b051b68085608260b1608160b650b32032b8b98681b5b26580b2b682b0826152b051b680b2808260b160216080b2b08261526052b051b16061502150b320))).map Grid.toRows)
private def box30502_11_gram12_run0 : Option (Grid 12) := box30502_11_gram12_run0Rows.map Grid.ofRows
private theorem box30502_11_gram12_run0_eq : (box30502_11_gram10_right.bind (run row30502Orientation.signs 32 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2b082b051b68085608260b1608160b650b32032b8b98681b5b26580b2b682b0826152b051b680b2808260b160216080b2b08261526052b051b16061502150b320)) = box30502_11_gram12_run0 := by decide +kernel

private def box30502_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram12_run0.bind (run row30502Orientation.signs 32 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2))).map Grid.toRows)
private def box30502_11_gram12_run32 : Option (Grid 12) := box30502_11_gram12_run32Rows.map Grid.ofRows
private theorem box30502_11_gram12_run32_eq : (box30502_11_gram12_run0.bind (run row30502Orientation.signs 32 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2)) = box30502_11_gram12_run32 := by decide +kernel

private def box30502_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram12_run32.bind (run row30502Orientation.signs 20 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093))).map Grid.toRows)
private def box30502_11_gram12_run64 : Option (Grid 12) := box30502_11_gram12_run64Rows.map Grid.ofRows
private theorem box30502_11_gram12_run64_eq : (box30502_11_gram12_run32.bind (run row30502Orientation.signs 20 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093)) = box30502_11_gram12_run64 := by decide +kernel

private theorem box30502_11_gram12_run : box30502_11_gram10_right.bind (run row30502Orientation.signs 84 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2b082b051b68085608260b1608160b650b32032b8b98681b5b26580b2b682b0826152b051b680b2808260b160216080b2b08261526052b051b16061502150b320) = box30502_11_gram12_run64 :=
  run_from_eq row30502Orientation.signs 32 52 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2b082b051b68085608260b1608160b650b32032b8b98681b5b26580b2b682b0826152b051b680b2808260b160216080b2b08261526052b051b16061502150b320 box30502_11_gram12_run0_eq (run_from_eq row30502Orientation.signs 32 20 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2 box30502_11_gram12_run32_eq (box30502_11_gram12_run64_eq))

def box30502_11_gram12 : Tree 12 := .close 84 0xb3828230b32032b88093986380b2b08290526381b051b280b1608230b320312032b892b6b2658093986380b2b682b0829052b9326381b0518230b3206320312032b892b681b5b26580b2b682b082b932b6808230b32032b8b265b160b6508230b32032b8b26580b2b082b051b68085608260b1608160b650b32032b8b98681b5b26580b2b682b0826152b051b680b2808260b160216080b2b08261526052b051b16061502150b320
private theorem box30502_11_gram12_checked : box30502_11_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram12_run (by decide +kernel)

def box30502_11_gram10 : Tree 12 := .split 29 0x32b8b32032b8b32032b8b26580b2b682b082b05182b0b680b280b160b320b051b160b680b051b160b082b051b086b165b065b685856060528520 0 5 (150515389589064) box30502_11_gram11 box30502_11_gram12
theorem box30502_11_gram10_checked : box30502_11_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram10_run box30502_11_gram10_left_eq box30502_11_gram10_right_eq box30502_11_gram11_checked box30502_11_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
