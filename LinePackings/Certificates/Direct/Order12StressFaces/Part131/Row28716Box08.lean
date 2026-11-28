module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box28716_8_start : Option (Grid 12) := box28716_8_startRows.map Grid.ofRows
private theorem box28716_8_start_eq : (some (angleStart row28716Pattern row28716Cuts (209329421742506, 209698857649439))) = box28716_8_start := by decide +kernel

private def box28716_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_8_start.bind (run row28716Orientation.signs 32 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a381a3b983ba53a853b753739182917581219085ba53ba97b875b8b198a1b5b3a5a5b3b9a3b1a391a381a3b983ba53a853a153b78185ba53bab3a5b1a5a5b385a3))).map Grid.toRows)
private def box28716_8_gram0_run0 : Option (Grid 12) := box28716_8_gram0_run0Rows.map Grid.ofRows
private theorem box28716_8_gram0_run0_eq : (box28716_8_start.bind (run row28716Orientation.signs 32 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a381a3b983ba53a853b753739182917581219085ba53ba97b875b8b198a1b5b3a5a5b3b9a3b1a391a381a3b983ba53a853a153b78185ba53bab3a5b1a5a5b385a3)) = box28716_8_gram0_run0 := by decide +kernel

private def box28716_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_8_gram0_run0.bind (run row28716Orientation.signs 32 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a3))).map Grid.toRows)
private def box28716_8_gram0_run32 : Option (Grid 12) := box28716_8_gram0_run32Rows.map Grid.ofRows
private theorem box28716_8_gram0_run32_eq : (box28716_8_gram0_run0.bind (run row28716Orientation.signs 32 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a3)) = box28716_8_gram0_run32 := by decide +kernel

private def box28716_8_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_8_gram0_run32.bind (run row28716Orientation.signs 5 0x9210219792a6a29671b4))).map Grid.toRows)
private def box28716_8_gram0_run64 : Option (Grid 12) := box28716_8_gram0_run64Rows.map Grid.ofRows
private theorem box28716_8_gram0_run64_eq : (box28716_8_gram0_run32.bind (run row28716Orientation.signs 5 0x9210219792a6a29671b4)) = box28716_8_gram0_run64 := by decide +kernel

private theorem box28716_8_gram0_run : box28716_8_start.bind (run row28716Orientation.signs 69 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a381a3b983ba53a853b753739182917581219085ba53ba97b875b8b198a1b5b3a5a5b3b9a3b1a391a381a3b983ba53a853a153b78185ba53bab3a5b1a5a5b385a3) = box28716_8_gram0_run64 :=
  run_from_eq row28716Orientation.signs 32 37 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a381a3b983ba53a853b753739182917581219085ba53ba97b875b8b198a1b5b3a5a5b3b9a3b1a391a381a3b983ba53a853a153b78185ba53bab3a5b1a5a5b385a3 box28716_8_gram0_run0_eq (run_from_eq row28716Orientation.signs 32 5 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a3 box28716_8_gram0_run32_eq (box28716_8_gram0_run64_eq))

def box28716_8_gram0 : Tree 12 := .close 69 0x9210219792a6a29671b4a2b391a3a983b75375819271a231219032102197b287a1b571b491a381a3a853b7537392758182712190321085ba53ba97b875b8b1982197a1b5738571b491a381a3b983ba53a853b753739182917581219085ba53ba97b875b8b198a1b5b3a5a5b3b9a3b1a391a381a3b983ba53a853a153b78185ba53bab3a5b1a5a5b385a3
private theorem box28716_8_gram0_checked : box28716_8_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_8_start = true :=
  Tree.checkToFrom_close_eq box28716_8_gram0_run (by decide +kernel)

def box28716_8 : CoherenceTree 12 := .box box28716_8_gram0

theorem box28716_8_checked : box28716_8.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box28716_8_gram0)
    box28716_8_start_eq box28716_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
