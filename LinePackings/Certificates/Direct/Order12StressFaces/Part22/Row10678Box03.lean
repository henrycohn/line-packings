module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10678_3_start : Option (Grid 12) := box10678_3_startRows.map Grid.ofRows
private theorem box10678_3_start_eq : (some (angleStart row10678Pattern row10678Cuts (205265626766245, 205635062673177))) = box10678_3_start := by decide +kernel

private def box10678_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_start.bind (run row10678Orientation.signs 10 0x32102130321074ba9083b0524391973121303210))).map Grid.toRows)
private def box10678_3_gram0_run0 : Option (Grid 12) := box10678_3_gram0_run0Rows.map Grid.ofRows
private theorem box10678_3_gram0_run0_eq : (box10678_3_start.bind (run row10678Orientation.signs 10 0x32102130321074ba9083b0524391973121303210)) = box10678_3_gram0_run0 := by decide +kernel

private theorem box10678_3_gram0_run : box10678_3_start.bind (run row10678Orientation.signs 10 0x32102130321074ba9083b0524391973121303210) = box10678_3_gram0_run0 :=
  box10678_3_gram0_run0_eq

private def box10678_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_3_gram0_run0 0 0 4 7 (-95990748326035) false).map Grid.toRows)
private def box10678_3_gram0_left : Option (Grid 12) := box10678_3_gram0_leftRows.map Grid.ofRows
private theorem box10678_3_gram0_left_eq : splitChild? row10678Orientation.signs box10678_3_gram0_run0 0 0 4 7 (-95990748326035) false = box10678_3_gram0_left := by decide +kernel

private def box10678_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_3_gram0_run0 0 0 4 7 (-95990748326035) true).map Grid.toRows)
private def box10678_3_gram0_right : Option (Grid 12) := box10678_3_gram0_rightRows.map Grid.ofRows
private theorem box10678_3_gram0_right_eq : splitChild? row10678Orientation.signs box10678_3_gram0_run0 0 0 4 7 (-95990748326035) true = box10678_3_gram0_right := by decide +kernel

private def box10678_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram0_left.bind (run row10678Orientation.signs 32 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b2547054506260524251b0415041403174ba43b7b4a742b5b87575b465b451b460b4b9a4b1a49784b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031))).map Grid.toRows)
private def box10678_3_gram1_run0 : Option (Grid 12) := box10678_3_gram1_run0Rows.map Grid.ofRows
private theorem box10678_3_gram1_run0_eq : (box10678_3_gram0_left.bind (run row10678Orientation.signs 32 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b2547054506260524251b0415041403174ba43b7b4a742b5b87575b465b451b460b4b9a4b1a49784b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031)) = box10678_3_gram1_run0 := by decide +kernel

private def box10678_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram1_run0.bind (run row10678Orientation.signs 19 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b254705450626052))).map Grid.toRows)
private def box10678_3_gram1_run32 : Option (Grid 12) := box10678_3_gram1_run32Rows.map Grid.ofRows
private theorem box10678_3_gram1_run32_eq : (box10678_3_gram1_run0.bind (run row10678Orientation.signs 19 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b254705450626052)) = box10678_3_gram1_run32 := by decide +kernel

private theorem box10678_3_gram1_run : box10678_3_gram0_left.bind (run row10678Orientation.signs 51 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b2547054506260524251b0415041403174ba43b7b4a742b5b87575b465b451b460b4b9a4b1a49784b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031) = box10678_3_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 19 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b2547054506260524251b0415041403174ba43b7b4a742b5b87575b465b451b460b4b9a4b1a49784b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031 box10678_3_gram1_run0_eq (box10678_3_gram1_run32_eq)

def box10678_3_gram1 : Tree 12 := .close 51 0xb641612064b921b961b7b4a7b985b87560b4b974b8749574b174b0748754b2547054506260524251b0415041403174ba43b7b4a742b5b87575b465b451b460b4b9a4b1a49784b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031
private theorem box10678_3_gram1_checked : box10678_3_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_3_gram1_run (by decide +kernel)

private def box10678_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031))).map Grid.toRows)
private def box10678_3_gram2_run0 : Option (Grid 12) := box10678_3_gram2_run0Rows.map Grid.ofRows
private theorem box10678_3_gram2_run0_eq : (box10678_3_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031)) = box10678_3_gram2_run0 := by decide +kernel

private theorem box10678_3_gram2_run : box10678_3_gram0_right.bind (run row10678Orientation.signs 8 0x43104031431040314310403143104031) = box10678_3_gram2_run0 :=
  box10678_3_gram2_run0_eq

private def box10678_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_3_gram2_run0 0 0 3 4 (90193791197643) false).map Grid.toRows)
private def box10678_3_gram2_left : Option (Grid 12) := box10678_3_gram2_leftRows.map Grid.ofRows
private theorem box10678_3_gram2_left_eq : splitChild? row10678Orientation.signs box10678_3_gram2_run0 0 0 3 4 (90193791197643) false = box10678_3_gram2_left := by decide +kernel

private def box10678_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_3_gram2_run0 0 0 3 4 (90193791197643) true).map Grid.toRows)
private def box10678_3_gram2_right : Option (Grid 12) := box10678_3_gram2_rightRows.map Grid.ofRows
private theorem box10678_3_gram2_right_eq : splitChild? row10678Orientation.signs box10678_3_gram2_run0 0 0 3 4 (90193791197643) true = box10678_3_gram2_right := by decide +kernel

private def box10678_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram2_left.bind (run row10678Orientation.signs 32 0x90529571504175ba5498a5b79276908451749571927197517251743075baa5b751747054518380435043403175baa598a5b75374957175baa598a5b797a45183a94395438143439175baa59853849184a94395438143))).map Grid.toRows)
private def box10678_3_gram3_run0 : Option (Grid 12) := box10678_3_gram3_run0Rows.map Grid.ofRows
private theorem box10678_3_gram3_run0_eq : (box10678_3_gram2_left.bind (run row10678Orientation.signs 32 0x90529571504175ba5498a5b79276908451749571927197517251743075baa5b751747054518380435043403175baa598a5b75374957175baa598a5b797a45183a94395438143439175baa59853849184a94395438143)) = box10678_3_gram3_run0 := by decide +kernel

private def box10678_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram3_run0.bind (run row10678Orientation.signs 11 0x90529571504175ba5498a5b792769084517495719271))).map Grid.toRows)
private def box10678_3_gram3_run32 : Option (Grid 12) := box10678_3_gram3_run32Rows.map Grid.ofRows
private theorem box10678_3_gram3_run32_eq : (box10678_3_gram3_run0.bind (run row10678Orientation.signs 11 0x90529571504175ba5498a5b792769084517495719271)) = box10678_3_gram3_run32 := by decide +kernel

private theorem box10678_3_gram3_run : box10678_3_gram2_left.bind (run row10678Orientation.signs 43 0x90529571504175ba5498a5b79276908451749571927197517251743075baa5b751747054518380435043403175baa598a5b75374957175baa598a5b797a45183a94395438143439175baa59853849184a94395438143) = box10678_3_gram3_run32 :=
  run_from_eq row10678Orientation.signs 32 11 0x90529571504175ba5498a5b79276908451749571927197517251743075baa5b751747054518380435043403175baa598a5b75374957175baa598a5b797a45183a94395438143439175baa59853849184a94395438143 box10678_3_gram3_run0_eq (box10678_3_gram3_run32_eq)

def box10678_3_gram3 : Tree 12 := .close 43 0x90529571504175ba5498a5b79276908451749571927197517251743075baa5b751747054518380435043403175baa598a5b75374957175baa598a5b797a45183a94395438143439175baa59853849184a94395438143
private theorem box10678_3_gram3_checked : box10678_3_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box10678_3_gram3_run (by decide +kernel)

private def box10678_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram2_right.bind (run row10678Orientation.signs 32 0x972097107296907697a4918490847054a94381437043975192317430431075ba5198a5b79184508451747093814380434031a540431075baa598908450845183a9439543a0438043a041403153404310938453845084a1838143403143104031))).map Grid.toRows)
private def box10678_3_gram4_run0 : Option (Grid 12) := box10678_3_gram4_run0Rows.map Grid.ofRows
private theorem box10678_3_gram4_run0_eq : (box10678_3_gram2_right.bind (run row10678Orientation.signs 32 0x972097107296907697a4918490847054a94381437043975192317430431075ba5198a5b79184508451747093814380434031a540431075baa598908450845183a9439543a0438043a041403153404310938453845084a1838143403143104031)) = box10678_3_gram4_run0 := by decide +kernel

private def box10678_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_3_gram4_run0.bind (run row10678Orientation.signs 16 0x972097107296907697a4918490847054a94381437043975192317430431075ba))).map Grid.toRows)
private def box10678_3_gram4_run32 : Option (Grid 12) := box10678_3_gram4_run32Rows.map Grid.ofRows
private theorem box10678_3_gram4_run32_eq : (box10678_3_gram4_run0.bind (run row10678Orientation.signs 16 0x972097107296907697a4918490847054a94381437043975192317430431075ba)) = box10678_3_gram4_run32 := by decide +kernel

private theorem box10678_3_gram4_run : box10678_3_gram2_right.bind (run row10678Orientation.signs 48 0x972097107296907697a4918490847054a94381437043975192317430431075ba5198a5b79184508451747093814380434031a540431075baa598908450845183a9439543a0438043a041403153404310938453845084a1838143403143104031) = box10678_3_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 16 0x972097107296907697a4918490847054a94381437043975192317430431075ba5198a5b79184508451747093814380434031a540431075baa598908450845183a9439543a0438043a041403153404310938453845084a1838143403143104031 box10678_3_gram4_run0_eq (box10678_3_gram4_run32_eq)

def box10678_3_gram4 : Tree 12 := .close 48 0x972097107296907697a4918490847054a94381437043975192317430431075ba5198a5b79184508451747093814380434031a540431075baa598908450845183a9439543a0438043a041403153404310938453845084a1838143403143104031
private theorem box10678_3_gram4_checked : box10678_3_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_3_gram4_run (by decide +kernel)

def box10678_3_gram2 : Tree 12 := .split 8 0x43104031431040314310403143104031 3 4 (90193791197643) box10678_3_gram3 box10678_3_gram4
private theorem box10678_3_gram2_checked : box10678_3_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_3_gram2_run box10678_3_gram2_left_eq box10678_3_gram2_right_eq box10678_3_gram3_checked box10678_3_gram4_checked

def box10678_3_gram0 : Tree 12 := .split 10 0x32102130321074ba9083b0524391973121303210 4 7 (-95990748326035) box10678_3_gram1 box10678_3_gram2
private theorem box10678_3_gram0_checked : box10678_3_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_3_start = true :=
  Tree.checkToFrom_split_eq box10678_3_gram0_run box10678_3_gram0_left_eq box10678_3_gram0_right_eq box10678_3_gram1_checked box10678_3_gram2_checked

def box10678_3 : CoherenceTree 12 := .box box10678_3_gram0

theorem box10678_3_checked : box10678_3.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10678_3_gram0)
    box10678_3_start_eq box10678_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
