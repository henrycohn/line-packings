module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10.Bounds

/-! # Gram checks for row 30502 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram9_left.bind (run row30502Orientation.signs 32 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b32032b880b2b082b05182b0b680b280b160b32032b8b082b05182b0b680b280b160b320b051b680b160b082b051b160b086b065b685b682856082606052b0518520))).map Grid.toRows)
private def box30502_10_gram10_run0 : Option (Grid 12) := box30502_10_gram10_run0Rows.map Grid.ofRows
private theorem box30502_10_gram10_run0_eq : (box30502_10_gram9_left.bind (run row30502Orientation.signs 32 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b32032b880b2b082b05182b0b680b280b160b32032b8b082b05182b0b680b280b160b320b051b680b160b082b051b160b086b065b685b682856082606052b0518520)) = box30502_10_gram10_run0 := by decide +kernel

private def box30502_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram10_run0.bind (run row30502Orientation.signs 20 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b320))).map Grid.toRows)
private def box30502_10_gram10_run32 : Option (Grid 12) := box30502_10_gram10_run32Rows.map Grid.ofRows
private theorem box30502_10_gram10_run32_eq : (box30502_10_gram10_run0.bind (run row30502Orientation.signs 20 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b320)) = box30502_10_gram10_run32 := by decide +kernel

private theorem box30502_10_gram10_run : box30502_10_gram9_left.bind (run row30502Orientation.signs 52 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b32032b880b2b082b05182b0b680b280b160b32032b8b082b05182b0b680b280b160b320b051b680b160b082b051b160b086b065b685b682856082606052b0518520) = box30502_10_gram10_run32 :=
  run_from_eq row30502Orientation.signs 32 20 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b32032b880b2b082b05182b0b680b280b160b32032b8b082b05182b0b680b280b160b320b051b680b160b082b051b160b086b065b685b682856082606052b0518520 box30502_10_gram10_run0_eq (box30502_10_gram10_run32_eq)

def box30502_10_gram10 : Tree 12 := .close 52 0xb073b382b082803270328230b720b32032b8b26580b2b682b0827032b051b680b280b1608230b32032b880b2b082b05182b0b680b280b160b32032b8b082b05182b0b680b280b160b320b051b680b160b082b051b160b086b065b685b682856082606052b0518520
theorem box30502_10_gram10_checked : box30502_10_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30502_10_gram10_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
