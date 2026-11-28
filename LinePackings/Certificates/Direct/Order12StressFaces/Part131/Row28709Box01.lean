module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box28709_1_start : Option (Grid 12) := box28709_1_startRows.map Grid.ofRows
private theorem box28709_1_start_eq : (some (angleStart row28709Pattern row28709Cuts (205265626766245, 206743370393976))) = box28709_1_start := by decide +kernel

private def box28709_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_start.bind (run row28709Orientation.signs 20 0x719464534091543164a960a9a6b354b3b65343a9b0a8b398b09394a0b9a8b9a343914091867194a0))).map Grid.toRows)
private def box28709_1_gram0_run0 : Option (Grid 12) := box28709_1_gram0_run0Rows.map Grid.ofRows
private theorem box28709_1_gram0_run0_eq : (box28709_1_start.bind (run row28709Orientation.signs 20 0x719464534091543164a960a9a6b354b3b65343a9b0a8b398b09394a0b9a8b9a343914091867194a0)) = box28709_1_gram0_run0 := by decide +kernel

private theorem box28709_1_gram0_run : box28709_1_start.bind (run row28709Orientation.signs 20 0x719464534091543164a960a9a6b354b3b65343a9b0a8b398b09394a0b9a8b9a343914091867194a0) = box28709_1_gram0_run0 :=
  box28709_1_gram0_run0_eq

private def box28709_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_1_gram0_run0 0 0 1 10 (167033383752956) false).map Grid.toRows)
private def box28709_1_gram0_left : Option (Grid 12) := box28709_1_gram0_leftRows.map Grid.ofRows
private theorem box28709_1_gram0_left_eq : splitChild? row28709Orientation.signs box28709_1_gram0_run0 0 0 1 10 (167033383752956) false = box28709_1_gram0_left := by decide +kernel

private def box28709_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_1_gram0_run0 0 0 1 10 (167033383752956) true).map Grid.toRows)
private def box28709_1_gram0_right : Option (Grid 12) := box28709_1_gram0_rightRows.map Grid.ofRows
private theorem box28709_1_gram0_right_eq : splitChild? row28709Orientation.signs box28709_1_gram0_run0 0 0 1 10 (167033383752956) true = box28709_1_gram0_right := by decide +kernel

private def box28709_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram0_left.bind (run row28709Orientation.signs 32 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a943a9b9a87194a6b3607270914091b05194a0ba40762097b87194b78450438491439170914091b05194a060a997b8b7a8b19891a381a3b043504343a1a781a031))).map Grid.toRows)
private def box28709_1_gram1_run0 : Option (Grid 12) := box28709_1_gram1_run0Rows.map Grid.ofRows
private theorem box28709_1_gram1_run0_eq : (box28709_1_gram0_left.bind (run row28709Orientation.signs 32 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a943a9b9a87194a6b3607270914091b05194a0ba40762097b87194b78450438491439170914091b05194a060a997b8b7a8b19891a381a3b043504343a1a781a031)) = box28709_1_gram1_run0 := by decide +kernel

private def box28709_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram1_run0.bind (run row28709Orientation.signs 32 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a9))).map Grid.toRows)
private def box28709_1_gram1_run32 : Option (Grid 12) := box28709_1_gram1_run32Rows.map Grid.ofRows
private theorem box28709_1_gram1_run32_eq : (box28709_1_gram1_run0.bind (run row28709Orientation.signs 32 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a9)) = box28709_1_gram1_run32 := by decide +kernel

private def box28709_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram1_run32.bind (run row28709Orientation.signs 10 0x4063604360727062709164906340649776947194))).map Grid.toRows)
private def box28709_1_gram1_run64 : Option (Grid 12) := box28709_1_gram1_run64Rows.map Grid.ofRows
private theorem box28709_1_gram1_run64_eq : (box28709_1_gram1_run32.bind (run row28709Orientation.signs 10 0x4063604360727062709164906340649776947194)) = box28709_1_gram1_run64 := by decide +kernel

private theorem box28709_1_gram1_run : box28709_1_gram0_left.bind (run row28709Orientation.signs 74 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a943a9b9a87194a6b3607270914091b05194a0ba40762097b87194b78450438491439170914091b05194a060a997b8b7a8b19891a381a3b043504343a1a781a031) = box28709_1_gram1_run64 :=
  run_from_eq row28709Orientation.signs 32 42 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a943a9b9a87194a6b3607270914091b05194a0ba40762097b87194b78450438491439170914091b05194a060a997b8b7a8b19891a381a3b043504343a1a781a031 box28709_1_gram1_run0_eq (run_from_eq row28709Orientation.signs 32 10 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a9 box28709_1_gram1_run32_eq (box28709_1_gram1_run64_eq))

def box28709_1_gram1 : Tree 12 := .close 74 0x40636043607270627091649063406497769471946094906464b360727062762043a9b6a86497769464b360727091978194a0ba40762043a976b8b6a8b39864977194b043607270914091978194a0ba40762086a943a9b9a87194a6b3607270914091b05194a0ba40762097b87194b78450438491439170914091b05194a060a997b8b7a8b19891a381a3b043504343a1a781a031
private theorem box28709_1_gram1_checked : box28709_1_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_1_gram1_run (by decide +kernel)

private def box28709_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram0_right.bind (run row28709Orientation.signs 30 0x6497769476206497709460727091978176207194709460727091978176207194709464b3978194a071944091978194a0719443914091978191a381a3))).map Grid.toRows)
private def box28709_1_gram2_run0 : Option (Grid 12) := box28709_1_gram2_run0Rows.map Grid.ofRows
private theorem box28709_1_gram2_run0_eq : (box28709_1_gram0_right.bind (run row28709Orientation.signs 30 0x6497769476206497709460727091978176207194709460727091978176207194709464b3978194a071944091978194a0719443914091978191a381a3)) = box28709_1_gram2_run0 := by decide +kernel

private theorem box28709_1_gram2_run : box28709_1_gram0_right.bind (run row28709Orientation.signs 30 0x6497769476206497709460727091978176207194709460727091978176207194709464b3978194a071944091978194a0719443914091978191a381a3) = box28709_1_gram2_run0 :=
  box28709_1_gram2_run0_eq

private def box28709_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_1_gram2_run0 0 0 1 10 (186888377073466) false).map Grid.toRows)
private def box28709_1_gram2_left : Option (Grid 12) := box28709_1_gram2_leftRows.map Grid.ofRows
private theorem box28709_1_gram2_left_eq : splitChild? row28709Orientation.signs box28709_1_gram2_run0 0 0 1 10 (186888377073466) false = box28709_1_gram2_left := by decide +kernel

private def box28709_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_1_gram2_run0 0 0 1 10 (186888377073466) true).map Grid.toRows)
private def box28709_1_gram2_right : Option (Grid 12) := box28709_1_gram2_rightRows.map Grid.ofRows
private theorem box28709_1_gram2_right_eq : splitChild? row28709Orientation.signs box28709_1_gram2_run0 0 0 1 10 (186888377073466) true = box28709_1_gram2_right := by decide +kernel

private def box28709_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram2_left.bind (run row28709Orientation.signs 27 0x96406430642043a96497429792767694609460727062709140919781649776947194978194a0762060a9719464b391a381a343a1a031))).map Grid.toRows)
private def box28709_1_gram3_run0 : Option (Grid 12) := box28709_1_gram3_run0Rows.map Grid.ofRows
private theorem box28709_1_gram3_run0_eq : (box28709_1_gram2_left.bind (run row28709Orientation.signs 27 0x96406430642043a96497429792767694609460727062709140919781649776947194978194a0762060a9719464b391a381a343a1a031)) = box28709_1_gram3_run0 := by decide +kernel

private theorem box28709_1_gram3_run : box28709_1_gram2_left.bind (run row28709Orientation.signs 27 0x96406430642043a96497429792767694609460727062709140919781649776947194978194a0762060a9719464b391a381a343a1a031) = box28709_1_gram3_run0 :=
  box28709_1_gram3_run0_eq

def box28709_1_gram3 : Tree 12 := .close 27 0x96406430642043a96497429792767694609460727062709140919781649776947194978194a0762060a9719464b391a381a343a1a031
private theorem box28709_1_gram3_checked : box28709_1_gram3.checkToFrom row28709Orientation.signs (fun _ => false) box28709_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box28709_1_gram3_run (by decide +kernel)

private def box28709_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_1_gram2_right.bind (run row28709Orientation.signs 31 0x762060a9a697a79476947094906464b39083607270626491439170914091978194a0762060a9769471946194709464b391a381a390a380a3607243a1a031))).map Grid.toRows)
private def box28709_1_gram4_run0 : Option (Grid 12) := box28709_1_gram4_run0Rows.map Grid.ofRows
private theorem box28709_1_gram4_run0_eq : (box28709_1_gram2_right.bind (run row28709Orientation.signs 31 0x762060a9a697a79476947094906464b39083607270626491439170914091978194a0762060a9769471946194709464b391a381a390a380a3607243a1a031)) = box28709_1_gram4_run0 := by decide +kernel

private theorem box28709_1_gram4_run : box28709_1_gram2_right.bind (run row28709Orientation.signs 31 0x762060a9a697a79476947094906464b39083607270626491439170914091978194a0762060a9769471946194709464b391a381a390a380a3607243a1a031) = box28709_1_gram4_run0 :=
  box28709_1_gram4_run0_eq

def box28709_1_gram4 : Tree 12 := .close 31 0x762060a9a697a79476947094906464b39083607270626491439170914091978194a0762060a9769471946194709464b391a381a390a380a3607243a1a031
private theorem box28709_1_gram4_checked : box28709_1_gram4.checkToFrom row28709Orientation.signs (fun _ => false) box28709_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box28709_1_gram4_run (by decide +kernel)

def box28709_1_gram2 : Tree 12 := .split 30 0x6497769476206497709460727091978176207194709460727091978176207194709464b3978194a071944091978194a0719443914091978191a381a3 1 10 (186888377073466) box28709_1_gram3 box28709_1_gram4
private theorem box28709_1_gram2_checked : box28709_1_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28709_1_gram2_run box28709_1_gram2_left_eq box28709_1_gram2_right_eq box28709_1_gram3_checked box28709_1_gram4_checked

def box28709_1_gram0 : Tree 12 := .split 20 0x719464534091543164a960a9a6b354b3b65343a9b0a8b398b09394a0b9a8b9a343914091867194a0 1 10 (167033383752956) box28709_1_gram1 box28709_1_gram2
private theorem box28709_1_gram0_checked : box28709_1_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_1_start = true :=
  Tree.checkToFrom_split_eq box28709_1_gram0_run box28709_1_gram0_left_eq box28709_1_gram0_right_eq box28709_1_gram1_checked box28709_1_gram2_checked

def box28709_1 : CoherenceTree 12 := .box box28709_1_gram0

theorem box28709_1_checked : box28709_1.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box28709_1_gram0)
    box28709_1_start_eq box28709_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
