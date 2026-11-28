module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

/-! # Gram checks for row 28422 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram30_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_14_gram31_run0 : Option (Grid 12) := box28422_14_gram31_run0Rows.map Grid.ofRows
private theorem box28422_14_gram31_run0_eq : (box28422_14_gram30_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_14_gram31_run0 := by decide +kernel

private theorem box28422_14_gram31_run : box28422_14_gram30_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_14_gram31_run0 :=
  box28422_14_gram31_run0_eq

private def box28422_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram31_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box28422_14_gram31_left : Option (Grid 12) := box28422_14_gram31_leftRows.map Grid.ofRows
private theorem box28422_14_gram31_left_eq : splitChild? row28422Orientation.signs box28422_14_gram31_run0 0 0 4 7 (-73916127129659) false = box28422_14_gram31_left := by decide +kernel

private def box28422_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram31_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box28422_14_gram31_right : Option (Grid 12) := box28422_14_gram31_rightRows.map Grid.ofRows
private theorem box28422_14_gram31_right_eq : splitChild? row28422Orientation.signs box28422_14_gram31_run0 0 0 4 7 (-73916127129659) true = box28422_14_gram31_right := by decide +kernel

private def box28422_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram31_left.bind (run row28422Orientation.signs 4 0x97a4a094a9749740))).map Grid.toRows)
private def box28422_14_gram32_run0 : Option (Grid 12) := box28422_14_gram32_run0Rows.map Grid.ofRows
private theorem box28422_14_gram32_run0_eq : (box28422_14_gram31_left.bind (run row28422Orientation.signs 4 0x97a4a094a9749740)) = box28422_14_gram32_run0 := by decide +kernel

private theorem box28422_14_gram32_run : box28422_14_gram31_left.bind (run row28422Orientation.signs 4 0x97a4a094a9749740) = box28422_14_gram32_run0 :=
  box28422_14_gram32_run0_eq

private def box28422_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram32_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box28422_14_gram32_left : Option (Grid 12) := box28422_14_gram32_leftRows.map Grid.ofRows
private theorem box28422_14_gram32_left_eq : splitChild? row28422Orientation.signs box28422_14_gram32_run0 0 0 0 7 (141622774436082) false = box28422_14_gram32_left := by decide +kernel

private def box28422_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram32_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box28422_14_gram32_right : Option (Grid 12) := box28422_14_gram32_rightRows.map Grid.ofRows
private theorem box28422_14_gram32_right_eq : splitChild? row28422Orientation.signs box28422_14_gram32_run0 0 0 0 7 (141622774436082) true = box28422_14_gram32_right := by decide +kernel

private def box28422_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram32_left.bind (run row28422Orientation.signs 9 0x8074807374a073a0a074a097a97497407340))).map Grid.toRows)
private def box28422_14_gram33_run0 : Option (Grid 12) := box28422_14_gram33_run0Rows.map Grid.ofRows
private theorem box28422_14_gram33_run0_eq : (box28422_14_gram32_left.bind (run row28422Orientation.signs 9 0x8074807374a073a0a074a097a97497407340)) = box28422_14_gram33_run0 := by decide +kernel

private theorem box28422_14_gram33_run : box28422_14_gram32_left.bind (run row28422Orientation.signs 9 0x8074807374a073a0a074a097a97497407340) = box28422_14_gram33_run0 :=
  box28422_14_gram33_run0_eq

def box28422_14_gram33 : Tree 12 := .close 9 0x8074807374a073a0a074a097a97497407340
private theorem box28422_14_gram33_checked : box28422_14_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram33_run (by decide +kernel)

private def box28422_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram32_right.bind (run row28422Orientation.signs 32 0x63a960a9a097a6946493a94063a9a097a940a097a6946493a091a190a940a074a097a940a097a940a0976390a940a087a893a940a697a087a893a9746072b78171909740))).map Grid.toRows)
private def box28422_14_gram34_run0 : Option (Grid 12) := box28422_14_gram34_run0Rows.map Grid.ofRows
private theorem box28422_14_gram34_run0_eq : (box28422_14_gram32_right.bind (run row28422Orientation.signs 32 0x63a960a9a097a6946493a94063a9a097a940a097a6946493a091a190a940a074a097a940a097a940a0976390a940a087a893a940a697a087a893a9746072b78171909740)) = box28422_14_gram34_run0 := by decide +kernel

private def box28422_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram34_run0.bind (run row28422Orientation.signs 2 0x63a960a9))).map Grid.toRows)
private def box28422_14_gram34_run32 : Option (Grid 12) := box28422_14_gram34_run32Rows.map Grid.ofRows
private theorem box28422_14_gram34_run32_eq : (box28422_14_gram34_run0.bind (run row28422Orientation.signs 2 0x63a960a9)) = box28422_14_gram34_run32 := by decide +kernel

private theorem box28422_14_gram34_run : box28422_14_gram32_right.bind (run row28422Orientation.signs 34 0x63a960a9a097a6946493a94063a9a097a940a097a6946493a091a190a940a074a097a940a097a940a0976390a940a087a893a940a697a087a893a9746072b78171909740) = box28422_14_gram34_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0x63a960a9a097a6946493a94063a9a097a940a097a6946493a091a190a940a074a097a940a097a940a0976390a940a087a893a940a697a087a893a9746072b78171909740 box28422_14_gram34_run0_eq (box28422_14_gram34_run32_eq)

private def box28422_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram34_run32 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box28422_14_gram34_left : Option (Grid 12) := box28422_14_gram34_leftRows.map Grid.ofRows
private theorem box28422_14_gram34_left_eq : splitChild? row28422Orientation.signs box28422_14_gram34_run32 0 0 4 7 (-96485009565134) false = box28422_14_gram34_left := by decide +kernel

private def box28422_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram34_run32 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box28422_14_gram34_right : Option (Grid 12) := box28422_14_gram34_rightRows.map Grid.ofRows
private theorem box28422_14_gram34_right_eq : splitChild? row28422Orientation.signs box28422_14_gram34_run32 0 0 4 7 (-96485009565134) true = box28422_14_gram34_right := by decide +kernel

private def box28422_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram34_left.bind (run row28422Orientation.signs 32 0x905150a9a09795b695a365a3a653b9715341a9409740a34063a971a970a9b7a8a697a097b1a554a3a893763254a19871ba90a1907190a940a34063a9a697a097b08797a471a4b0627632b78171903270a940974073407620))).map Grid.toRows)
private def box28422_14_gram35_run0 : Option (Grid 12) := box28422_14_gram35_run0Rows.map Grid.ofRows
private theorem box28422_14_gram35_run0_eq : (box28422_14_gram34_left.bind (run row28422Orientation.signs 32 0x905150a9a09795b695a365a3a653b9715341a9409740a34063a971a970a9b7a8a697a097b1a554a3a893763254a19871ba90a1907190a940a34063a9a697a097b08797a471a4b0627632b78171903270a940974073407620)) = box28422_14_gram35_run0 := by decide +kernel

private def box28422_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram35_run0.bind (run row28422Orientation.signs 12 0x905150a9a09795b695a365a3a653b9715341a9409740a340))).map Grid.toRows)
private def box28422_14_gram35_run32 : Option (Grid 12) := box28422_14_gram35_run32Rows.map Grid.ofRows
private theorem box28422_14_gram35_run32_eq : (box28422_14_gram35_run0.bind (run row28422Orientation.signs 12 0x905150a9a09795b695a365a3a653b9715341a9409740a340)) = box28422_14_gram35_run32 := by decide +kernel

private theorem box28422_14_gram35_run : box28422_14_gram34_left.bind (run row28422Orientation.signs 44 0x905150a9a09795b695a365a3a653b9715341a9409740a34063a971a970a9b7a8a697a097b1a554a3a893763254a19871ba90a1907190a940a34063a9a697a097b08797a471a4b0627632b78171903270a940974073407620) = box28422_14_gram35_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0x905150a9a09795b695a365a3a653b9715341a9409740a34063a971a970a9b7a8a697a097b1a554a3a893763254a19871ba90a1907190a940a34063a9a697a097b08797a471a4b0627632b78171903270a940974073407620 box28422_14_gram35_run0_eq (box28422_14_gram35_run32_eq)

def box28422_14_gram35 : Tree 12 := .close 44 0x905150a9a09795b695a365a3a653b9715341a9409740a34063a971a970a9b7a8a697a097b1a554a3a893763254a19871ba90a1907190a940a34063a9a697a097b08797a471a4b0627632b78171903270a940974073407620
private theorem box28422_14_gram35_checked : box28422_14_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram35_run (by decide +kernel)

private def box28422_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram34_right.bind (run row28422Orientation.signs 32 0x61b8b19886a7a6976197b1a57184869376429781b9a0ba90428082704270a94081309810841063a9a6976497b087a087a694718470848074a893849364938073b0629871a9409740a3407340))).map Grid.toRows)
private def box28422_14_gram36_run0 : Option (Grid 12) := box28422_14_gram36_run0Rows.map Grid.ofRows
private theorem box28422_14_gram36_run0_eq : (box28422_14_gram34_right.bind (run row28422Orientation.signs 32 0x61b8b19886a7a6976197b1a57184869376429781b9a0ba90428082704270a94081309810841063a9a6976497b087a087a694718470848074a893849364938073b0629871a9409740a3407340)) = box28422_14_gram36_run0 := by decide +kernel

private def box28422_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram36_run0.bind (run row28422Orientation.signs 6 0x61b8b19886a7a6976197b1a5))).map Grid.toRows)
private def box28422_14_gram36_run32 : Option (Grid 12) := box28422_14_gram36_run32Rows.map Grid.ofRows
private theorem box28422_14_gram36_run32_eq : (box28422_14_gram36_run0.bind (run row28422Orientation.signs 6 0x61b8b19886a7a6976197b1a5)) = box28422_14_gram36_run32 := by decide +kernel

private theorem box28422_14_gram36_run : box28422_14_gram34_right.bind (run row28422Orientation.signs 38 0x61b8b19886a7a6976197b1a57184869376429781b9a0ba90428082704270a94081309810841063a9a6976497b087a087a694718470848074a893849364938073b0629871a9409740a3407340) = box28422_14_gram36_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x61b8b19886a7a6976197b1a57184869376429781b9a0ba90428082704270a94081309810841063a9a6976497b087a087a694718470848074a893849364938073b0629871a9409740a3407340 box28422_14_gram36_run0_eq (box28422_14_gram36_run32_eq)

def box28422_14_gram36 : Tree 12 := .close 38 0x61b8b19886a7a6976197b1a57184869376429781b9a0ba90428082704270a94081309810841063a9a6976497b087a087a694718470848074a893849364938073b0629871a9409740a3407340
private theorem box28422_14_gram36_checked : box28422_14_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram36_run (by decide +kernel)

def box28422_14_gram34 : Tree 12 := .split 34 0x63a960a9a097a6946493a94063a9a097a940a097a6946493a091a190a940a074a097a940a097a940a0976390a940a087a893a940a697a087a893a9746072b78171909740 4 7 (-96485009565134) box28422_14_gram35 box28422_14_gram36
private theorem box28422_14_gram34_checked : box28422_14_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram34_run box28422_14_gram34_left_eq box28422_14_gram34_right_eq box28422_14_gram35_checked box28422_14_gram36_checked

def box28422_14_gram32 : Tree 12 := .split 4 0x97a4a094a9749740 0 7 (141622774436082) box28422_14_gram33 box28422_14_gram34
private theorem box28422_14_gram32_checked : box28422_14_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram32_run box28422_14_gram32_left_eq box28422_14_gram32_right_eq box28422_14_gram33_checked box28422_14_gram34_checked

private def box28422_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram31_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_14_gram37_run0 : Option (Grid 12) := box28422_14_gram37_run0Rows.map Grid.ofRows
private theorem box28422_14_gram37_run0_eq : (box28422_14_gram31_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_14_gram37_run0 := by decide +kernel

private theorem box28422_14_gram37_run : box28422_14_gram31_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_14_gram37_run0 :=
  box28422_14_gram37_run0_eq

def box28422_14_gram37 : Tree 12 := .close 2 0x70848074
private theorem box28422_14_gram37_checked : box28422_14_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram37_run (by decide +kernel)

def box28422_14_gram31 : Tree 12 := .split 2 0x97817190 4 7 (-73916127129659) box28422_14_gram32 box28422_14_gram37
theorem box28422_14_gram31_checked : box28422_14_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram31_run box28422_14_gram31_left_eq box28422_14_gram31_right_eq box28422_14_gram32_checked box28422_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
