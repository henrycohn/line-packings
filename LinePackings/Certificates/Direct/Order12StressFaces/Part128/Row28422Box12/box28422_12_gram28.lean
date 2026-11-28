module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.Bounds

/-! # Gram checks for row 28422 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_12_gram28_run : box28422_12_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_12_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_12_gram6_right

private def box28422_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram6_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box28422_12_gram28_left : Option (Grid 12) := box28422_12_gram28_leftRows.map Grid.ofRows
private theorem box28422_12_gram28_left_eq : splitChild? row28422Orientation.signs box28422_12_gram6_right 0 0 0 7 (163089952817594) false = box28422_12_gram28_left := by decide +kernel

private def box28422_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram6_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box28422_12_gram28_right : Option (Grid 12) := box28422_12_gram28_rightRows.map Grid.ofRows
private theorem box28422_12_gram28_right_eq : splitChild? row28422Orientation.signs box28422_12_gram6_right 0 0 0 7 (163089952817594) true = box28422_12_gram28_right := by decide +kernel

private def box28422_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram28_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_12_gram29_run0 : Option (Grid 12) := box28422_12_gram29_run0Rows.map Grid.ofRows
private theorem box28422_12_gram29_run0_eq : (box28422_12_gram28_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_12_gram29_run0 := by decide +kernel

private theorem box28422_12_gram29_run : box28422_12_gram28_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_12_gram29_run0 :=
  box28422_12_gram29_run0_eq

private def box28422_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram29_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box28422_12_gram29_left : Option (Grid 12) := box28422_12_gram29_leftRows.map Grid.ofRows
private theorem box28422_12_gram29_left_eq : splitChild? row28422Orientation.signs box28422_12_gram29_run0 0 0 4 7 (-72088758595504) false = box28422_12_gram29_left := by decide +kernel

private def box28422_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram29_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box28422_12_gram29_right : Option (Grid 12) := box28422_12_gram29_rightRows.map Grid.ofRows
private theorem box28422_12_gram29_right_eq : splitChild? row28422Orientation.signs box28422_12_gram29_run0 0 0 4 7 (-72088758595504) true = box28422_12_gram29_right := by decide +kernel

private def box28422_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram29_left.bind (run row28422Orientation.signs 32 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a94063a9a097a69450a3649354a1a091b4816390a190a940a340a097b1a56094a190a940a097a940a097a940a6976497a097a087a893649376926390a97497a49740))).map Grid.toRows)
private def box28422_12_gram30_run0 : Option (Grid 12) := box28422_12_gram30_run0Rows.map Grid.ofRows
private theorem box28422_12_gram30_run0_eq : (box28422_12_gram29_left.bind (run row28422Orientation.signs 32 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a94063a9a097a69450a3649354a1a091b4816390a190a940a340a097b1a56094a190a940a097a940a097a940a6976497a097a087a893649376926390a97497a49740)) = box28422_12_gram30_run0 := by decide +kernel

private def box28422_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram30_run0.bind (run row28422Orientation.signs 32 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a940))).map Grid.toRows)
private def box28422_12_gram30_run32 : Option (Grid 12) := box28422_12_gram30_run32Rows.map Grid.ofRows
private theorem box28422_12_gram30_run32_eq : (box28422_12_gram30_run0.bind (run row28422Orientation.signs 32 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a940)) = box28422_12_gram30_run32 := by decide +kernel

private def box28422_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram30_run32.bind (run row28422Orientation.signs 2 0xa097b1a5))).map Grid.toRows)
private def box28422_12_gram30_run64 : Option (Grid 12) := box28422_12_gram30_run64Rows.map Grid.ofRows
private theorem box28422_12_gram30_run64_eq : (box28422_12_gram30_run32.bind (run row28422Orientation.signs 2 0xa097b1a5)) = box28422_12_gram30_run64 := by decide +kernel

private theorem box28422_12_gram30_run : box28422_12_gram29_left.bind (run row28422Orientation.signs 66 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a94063a9a097a69450a3649354a1a091b4816390a190a940a340a097b1a56094a190a940a097a940a097a940a6976497a097a087a893649376926390a97497a49740) = box28422_12_gram30_run64 :=
  run_from_eq row28422Orientation.signs 32 34 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a94063a9a097a69450a3649354a1a091b4816390a190a940a340a097b1a56094a190a940a097a940a097a940a6976497a097a087a893649376926390a97497a49740 box28422_12_gram30_run0_eq (run_from_eq row28422Orientation.signs 32 2 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a940 box28422_12_gram30_run32_eq (box28422_12_gram30_run64_eq))

private def box28422_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram30_run64 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box28422_12_gram30_left : Option (Grid 12) := box28422_12_gram30_leftRows.map Grid.ofRows
private theorem box28422_12_gram30_left_eq : splitChild? row28422Orientation.signs box28422_12_gram30_run64 0 0 4 7 (-94839057151027) false = box28422_12_gram30_left := by decide +kernel

private def box28422_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram30_run64 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box28422_12_gram30_right : Option (Grid 12) := box28422_12_gram30_rightRows.map Grid.ofRows
private theorem box28422_12_gram30_right_eq : splitChild? row28422Orientation.signs box28422_12_gram30_run64 0 0 4 7 (-94839057151027) true = box28422_12_gram30_right := by decide +kernel

private def box28422_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram30_left.bind (run row28422Orientation.signs 16 0xb791b781b97197a07190a940a097b1a597a471a470a4a074ba91ba51a190a940))).map Grid.toRows)
private def box28422_12_gram31_run0 : Option (Grid 12) := box28422_12_gram31_run0Rows.map Grid.ofRows
private theorem box28422_12_gram31_run0_eq : (box28422_12_gram30_left.bind (run row28422Orientation.signs 16 0xb791b781b97197a07190a940a097b1a597a471a470a4a074ba91ba51a190a940)) = box28422_12_gram31_run0 := by decide +kernel

private theorem box28422_12_gram31_run : box28422_12_gram30_left.bind (run row28422Orientation.signs 16 0xb791b781b97197a07190a940a097b1a597a471a470a4a074ba91ba51a190a940) = box28422_12_gram31_run0 :=
  box28422_12_gram31_run0_eq

def box28422_12_gram31 : Tree 12 := .close 16 0xb791b781b97197a07190a940a097b1a597a471a470a4a074ba91ba51a190a940
private theorem box28422_12_gram31_checked : box28422_12_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram31_run (by decide +kernel)

private def box28422_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram30_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_12_gram32_run0 : Option (Grid 12) := box28422_12_gram32_run0Rows.map Grid.ofRows
private theorem box28422_12_gram32_run0_eq : (box28422_12_gram30_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_12_gram32_run0 := by decide +kernel

private theorem box28422_12_gram32_run : box28422_12_gram30_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_12_gram32_run0 :=
  box28422_12_gram32_run0_eq

def box28422_12_gram32 : Tree 12 := .close 2 0x70848074
private theorem box28422_12_gram32_checked : box28422_12_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram32_run (by decide +kernel)

def box28422_12_gram30 : Tree 12 := .split 66 0xa097b1a5ba91ba51ba90a190b1a5b084b451ba90b1a5b084b451ba90a940a097b496b1a56493b06254a1b9a0ba90a190a94063a960a9a097a694b0846493b451b051a94063a9a097a69450a3649354a1a091b4816390a190a940a340a097b1a56094a190a940a097a940a097a940a6976497a097a087a893649376926390a97497a49740 4 7 (-94839057151027) box28422_12_gram31 box28422_12_gram32
private theorem box28422_12_gram30_checked : box28422_12_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram30_run box28422_12_gram30_left_eq box28422_12_gram30_right_eq box28422_12_gram31_checked box28422_12_gram32_checked

private def box28422_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram29_right.bind (run row28422Orientation.signs 5 0x80747083804384707340))).map Grid.toRows)
private def box28422_12_gram33_run0 : Option (Grid 12) := box28422_12_gram33_run0Rows.map Grid.ofRows
private theorem box28422_12_gram33_run0_eq : (box28422_12_gram29_right.bind (run row28422Orientation.signs 5 0x80747083804384707340)) = box28422_12_gram33_run0 := by decide +kernel

private theorem box28422_12_gram33_run : box28422_12_gram29_right.bind (run row28422Orientation.signs 5 0x80747083804384707340) = box28422_12_gram33_run0 :=
  box28422_12_gram33_run0_eq

def box28422_12_gram33 : Tree 12 := .close 5 0x80747083804384707340
private theorem box28422_12_gram33_checked : box28422_12_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram33_run (by decide +kernel)

def box28422_12_gram29 : Tree 12 := .split 2 0x97817190 4 7 (-72088758595504) box28422_12_gram30 box28422_12_gram33
private theorem box28422_12_gram29_checked : box28422_12_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram29_run box28422_12_gram29_left_eq box28422_12_gram29_right_eq box28422_12_gram30_checked box28422_12_gram33_checked

private def box28422_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram28_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120))).map Grid.toRows)
private def box28422_12_gram34_run0 : Option (Grid 12) := box28422_12_gram34_run0Rows.map Grid.ofRows
private theorem box28422_12_gram34_run0_eq : (box28422_12_gram28_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120)) = box28422_12_gram34_run0 := by decide +kernel

private theorem box28422_12_gram34_run : box28422_12_gram28_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120) = box28422_12_gram34_run0 :=
  box28422_12_gram34_run0_eq

private def box28422_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram34_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box28422_12_gram34_left : Option (Grid 12) := box28422_12_gram34_leftRows.map Grid.ofRows
private theorem box28422_12_gram34_left_eq : splitChild? row28422Orientation.signs box28422_12_gram34_run0 0 0 4 7 (-72088758595504) false = box28422_12_gram34_left := by decide +kernel

private def box28422_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram34_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box28422_12_gram34_right : Option (Grid 12) := box28422_12_gram34_rightRows.map Grid.ofRows
private theorem box28422_12_gram34_right_eq : splitChild? row28422Orientation.signs box28422_12_gram34_run0 0 0 4 7 (-72088758595504) true = box28422_12_gram34_right := by decide +kernel

private def box28422_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram34_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box28422_12_gram35_run0 : Option (Grid 12) := box28422_12_gram35_run0Rows.map Grid.ofRows
private theorem box28422_12_gram35_run0_eq : (box28422_12_gram34_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_12_gram35_run0 := by decide +kernel

private theorem box28422_12_gram35_run : box28422_12_gram34_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_12_gram35_run0 :=
  box28422_12_gram35_run0_eq

private def box28422_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram35_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box28422_12_gram35_left : Option (Grid 12) := box28422_12_gram35_leftRows.map Grid.ofRows
private theorem box28422_12_gram35_left_eq : splitChild? row28422Orientation.signs box28422_12_gram35_run0 0 0 0 7 (185840251373117) false = box28422_12_gram35_left := by decide +kernel

private def box28422_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram35_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box28422_12_gram35_right : Option (Grid 12) := box28422_12_gram35_rightRows.map Grid.ofRows
private theorem box28422_12_gram35_right_eq : splitChild? row28422Orientation.signs box28422_12_gram35_run0 0 0 0 7 (185840251373117) true = box28422_12_gram35_right := by decide +kernel

private def box28422_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram35_left.bind (run row28422Orientation.signs 27 0xa097a091a190a940a097a940a097a940a097b1a5a190a940a097a940a097a940a09760726390a940a0979276a940a097a97476929740))).map Grid.toRows)
private def box28422_12_gram36_run0 : Option (Grid 12) := box28422_12_gram36_run0Rows.map Grid.ofRows
private theorem box28422_12_gram36_run0_eq : (box28422_12_gram35_left.bind (run row28422Orientation.signs 27 0xa097a091a190a940a097a940a097a940a097b1a5a190a940a097a940a097a940a09760726390a940a0979276a940a097a97476929740)) = box28422_12_gram36_run0 := by decide +kernel

private theorem box28422_12_gram36_run : box28422_12_gram35_left.bind (run row28422Orientation.signs 27 0xa097a091a190a940a097a940a097a940a097b1a5a190a940a097a940a097a940a09760726390a940a0979276a940a097a97476929740) = box28422_12_gram36_run0 :=
  box28422_12_gram36_run0_eq

private def box28422_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram36_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box28422_12_gram36_left : Option (Grid 12) := box28422_12_gram36_leftRows.map Grid.ofRows
private theorem box28422_12_gram36_left_eq : splitChild? row28422Orientation.signs box28422_12_gram36_run0 0 0 4 7 (-94839057151027) false = box28422_12_gram36_left := by decide +kernel

private def box28422_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram36_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box28422_12_gram36_right : Option (Grid 12) := box28422_12_gram36_rightRows.map Grid.ofRows
private theorem box28422_12_gram36_right_eq : splitChild? row28422Orientation.signs box28422_12_gram36_run0 0 0 4 7 (-94839057151027) true = box28422_12_gram36_right := by decide +kernel

private def box28422_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram36_left.bind (run row28422Orientation.signs 32 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697a097b08464936072b062b451a940762063a960a9a697a097607254a1a091b471a190a940762060a9a697a0977692a091b781a190719092703270a94097407340))).map Grid.toRows)
private def box28422_12_gram37_run0 : Option (Grid 12) := box28422_12_gram37_run0Rows.map Grid.ofRows
private theorem box28422_12_gram37_run0_eq : (box28422_12_gram36_left.bind (run row28422Orientation.signs 32 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697a097b08464936072b062b451a940762063a960a9a697a097607254a1a091b471a190a940762060a9a697a0977692a091b781a190719092703270a94097407340)) = box28422_12_gram37_run0 := by decide +kernel

private def box28422_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram37_run0.bind (run row28422Orientation.signs 32 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697))).map Grid.toRows)
private def box28422_12_gram37_run32 : Option (Grid 12) := box28422_12_gram37_run32Rows.map Grid.ofRows
private theorem box28422_12_gram37_run32_eq : (box28422_12_gram37_run0.bind (run row28422Orientation.signs 32 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697)) = box28422_12_gram37_run32 := by decide +kernel

private def box28422_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram37_run32.bind (run row28422Orientation.signs 26 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a690))).map Grid.toRows)
private def box28422_12_gram37_run64 : Option (Grid 12) := box28422_12_gram37_run64Rows.map Grid.ofRows
private theorem box28422_12_gram37_run64_eq : (box28422_12_gram37_run32.bind (run row28422Orientation.signs 26 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a690)) = box28422_12_gram37_run64 := by decide +kernel

private theorem box28422_12_gram37_run : box28422_12_gram36_left.bind (run row28422Orientation.signs 90 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697a097b08464936072b062b451a940762063a960a9a697a097607254a1a091b471a190a940762060a9a697a0977692a091b781a190719092703270a94097407340) = box28422_12_gram37_run64 :=
  run_from_eq row28422Orientation.signs 32 58 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697a097b08464936072b062b451a940762063a960a9a697a097607254a1a091b471a190a940762060a9a697a0977692a091b781a190719092703270a94097407340 box28422_12_gram37_run0_eq (run_from_eq row28422Orientation.signs 32 26 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697 box28422_12_gram37_run32_eq (box28422_12_gram37_run64_eq))

def box28422_12_gram37 : Tree 12 := .close 90 0xb187b7a5b1a571a5ba95a195ba75b97575a475915491b781ba90a940951050a9a09795b6b1a565a3a653b0615041b9a0ba90a6906190a940a34063a960a9a09754a3a6536072b0627632b0616190a940a34063a960a96197a097b1a5a653654360727632ba90a69064906190a940a34063a9a697a097b08464936072b062b451a940762063a960a9a697a097607254a1a091b471a190a940762060a9a697a0977692a091b781a190719092703270a94097407340
private theorem box28422_12_gram37_checked : box28422_12_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram37_run (by decide +kernel)

private def box28422_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram36_right.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a0977184b084b4826072a0919781b481428198718271b0217190619021909270a94084308130a08792767184a8748074a89384938193769297819871719092709740))).map Grid.toRows)
private def box28422_12_gram38_run0 : Option (Grid 12) := box28422_12_gram38_run0Rows.map Grid.ofRows
private theorem box28422_12_gram38_run0_eq : (box28422_12_gram36_right.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a0977184b084b4826072a0919781b481428198718271b0217190619021909270a94084308130a08792767184a8748074a89384938193769297819871719092709740)) = box28422_12_gram38_run0 := by decide +kernel

private def box28422_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram38_run0.bind (run row28422Orientation.signs 28 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a097))).map Grid.toRows)
private def box28422_12_gram38_run32 : Option (Grid 12) := box28422_12_gram38_run32Rows.map Grid.ofRows
private theorem box28422_12_gram38_run32_eq : (box28422_12_gram38_run0.bind (run row28422Orientation.signs 28 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a097)) = box28422_12_gram38_run32 := by decide +kernel

private theorem box28422_12_gram38_run : box28422_12_gram36_right.bind (run row28422Orientation.signs 60 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a0977184b084b4826072a0919781b481428198718271b0217190619021909270a94084308130a08792767184a8748074a89384938193769297819871719092709740) = box28422_12_gram38_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a0977184b084b4826072a0919781b481428198718271b0217190619021909270a94084308130a08792767184a8748074a89384938193769297819871719092709740 box28422_12_gram38_run0_eq (box28422_12_gram38_run32_eq)

def box28422_12_gram38 : Tree 12 := .close 60 0x21b821b6b296b1a5ba6392718271b921a690219063a9b398a6976197a097b2969276b1a5b9a0ba9076909270a940a340762060a9a697a0977184b084b4826072a0919781b481428198718271b0217190619021909270a94084308130a08792767184a8748074a89384938193769297819871719092709740
private theorem box28422_12_gram38_checked : box28422_12_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram38_run (by decide +kernel)

def box28422_12_gram36 : Tree 12 := .split 27 0xa097a091a190a940a097a940a097a940a097b1a5a190a940a097a940a097a940a09760726390a940a0979276a940a097a97476929740 4 7 (-94839057151027) box28422_12_gram37 box28422_12_gram38
private theorem box28422_12_gram36_checked : box28422_12_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram36_run box28422_12_gram36_left_eq box28422_12_gram36_right_eq box28422_12_gram37_checked box28422_12_gram38_checked

private def box28422_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram35_right.bind (run row28422Orientation.signs 2 0x63907320))).map Grid.toRows)
private def box28422_12_gram39_run0 : Option (Grid 12) := box28422_12_gram39_run0Rows.map Grid.ofRows
private theorem box28422_12_gram39_run0_eq : (box28422_12_gram35_right.bind (run row28422Orientation.signs 2 0x63907320)) = box28422_12_gram39_run0 := by decide +kernel

private theorem box28422_12_gram39_run : box28422_12_gram35_right.bind (run row28422Orientation.signs 2 0x63907320) = box28422_12_gram39_run0 :=
  box28422_12_gram39_run0_eq

private def box28422_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram39_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box28422_12_gram39_left : Option (Grid 12) := box28422_12_gram39_leftRows.map Grid.ofRows
private theorem box28422_12_gram39_left_eq : splitChild? row28422Orientation.signs box28422_12_gram39_run0 0 0 4 7 (-94839057151027) false = box28422_12_gram39_left := by decide +kernel

private def box28422_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram39_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box28422_12_gram39_right : Option (Grid 12) := box28422_12_gram39_rightRows.map Grid.ofRows
private theorem box28422_12_gram39_right_eq : splitChild? row28422Orientation.signs box28422_12_gram39_run0 0 0 4 7 (-94839057151027) true = box28422_12_gram39_right := by decide +kernel

private def box28422_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram39_left.bind (run row28422Orientation.signs 9 0xa0974231a9402130a097a974327097407340))).map Grid.toRows)
private def box28422_12_gram40_run0 : Option (Grid 12) := box28422_12_gram40_run0Rows.map Grid.ofRows
private theorem box28422_12_gram40_run0_eq : (box28422_12_gram39_left.bind (run row28422Orientation.signs 9 0xa0974231a9402130a097a974327097407340)) = box28422_12_gram40_run0 := by decide +kernel

private theorem box28422_12_gram40_run : box28422_12_gram39_left.bind (run row28422Orientation.signs 9 0xa0974231a9402130a097a974327097407340) = box28422_12_gram40_run0 :=
  box28422_12_gram40_run0_eq

private def box28422_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram40_run0 0 0 0 7 (197215400650878) false).map Grid.toRows)
private def box28422_12_gram40_left : Option (Grid 12) := box28422_12_gram40_leftRows.map Grid.ofRows
private theorem box28422_12_gram40_left_eq : splitChild? row28422Orientation.signs box28422_12_gram40_run0 0 0 0 7 (197215400650878) false = box28422_12_gram40_left := by decide +kernel

private def box28422_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram40_run0 0 0 0 7 (197215400650878) true).map Grid.toRows)
private def box28422_12_gram40_right : Option (Grid 12) := box28422_12_gram40_rightRows.map Grid.ofRows
private theorem box28422_12_gram40_right_eq : splitChild? row28422Orientation.signs box28422_12_gram40_run0 0 0 0 7 (197215400650878) true = box28422_12_gram40_right := by decide +kernel

private def box28422_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram40_left.bind (run row28422Orientation.signs 32 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690a94063a9a6976197a0976097b16565a360727632a690a94063a9a6976197a09760727632a94063a9a697a097a1906190a940a074769271909270327097407340))).map Grid.toRows)
private def box28422_12_gram41_run0 : Option (Grid 12) := box28422_12_gram41_run0Rows.map Grid.ofRows
private theorem box28422_12_gram41_run0_eq : (box28422_12_gram40_left.bind (run row28422Orientation.signs 32 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690a94063a9a6976197a0976097b16565a360727632a690a94063a9a6976197a09760727632a94063a9a697a097a1906190a940a074769271909270327097407340)) = box28422_12_gram41_run0 := by decide +kernel

private def box28422_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram41_run0.bind (run row28422Orientation.signs 32 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690))).map Grid.toRows)
private def box28422_12_gram41_run32 : Option (Grid 12) := box28422_12_gram41_run32Rows.map Grid.ofRows
private theorem box28422_12_gram41_run32_eq : (box28422_12_gram41_run0.bind (run row28422Orientation.signs 32 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690)) = box28422_12_gram41_run32 := by decide +kernel

private def box28422_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram41_run32.bind (run row28422Orientation.signs 8 0xb08480748493b07298b1b781b481b971))).map Grid.toRows)
private def box28422_12_gram41_run64 : Option (Grid 12) := box28422_12_gram41_run64Rows.map Grid.ofRows
private theorem box28422_12_gram41_run64_eq : (box28422_12_gram41_run32.bind (run row28422Orientation.signs 8 0xb08480748493b07298b1b781b481b971)) = box28422_12_gram41_run64 := by decide +kernel

private theorem box28422_12_gram41_run : box28422_12_gram40_left.bind (run row28422Orientation.signs 72 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690a94063a9a6976197a0976097b16565a360727632a690a94063a9a6976197a09760727632a94063a9a697a097a1906190a940a074769271909270327097407340) = box28422_12_gram41_run64 :=
  run_from_eq row28422Orientation.signs 32 40 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690a94063a9a6976197a0976097b16565a360727632a690a94063a9a6976197a09760727632a94063a9a697a097a1906190a940a074769271909270327097407340 box28422_12_gram41_run0_eq (run_from_eq row28422Orientation.signs 32 8 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690 box28422_12_gram41_run32_eq (box28422_12_gram41_run64_eq))

def box28422_12_gram41 : Tree 12 := .close 72 0xb08480748493b07298b1b781b481b971b471b490b2969276b1a5b091b781b971ba51ba90b1a5b062b061b9a0ba90a190a9406197a0976097b796b1a5b061ba90b16565a36072b0627632b471b061a690a94063a9a6976197a0976097b16565a360727632a690a94063a9a6976197a09760727632a94063a9a697a097a1906190a940a074769271909270327097407340
private theorem box28422_12_gram41_checked : box28422_12_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram41_run (by decide +kernel)

private def box28422_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram40_right.bind (run row28422Orientation.signs 17 0x6190b05164977692509195a392838271a9402130a074719092703270974073407320))).map Grid.toRows)
private def box28422_12_gram42_run0 : Option (Grid 12) := box28422_12_gram42_run0Rows.map Grid.ofRows
private theorem box28422_12_gram42_run0_eq : (box28422_12_gram40_right.bind (run row28422Orientation.signs 17 0x6190b05164977692509195a392838271a9402130a074719092703270974073407320)) = box28422_12_gram42_run0 := by decide +kernel

private theorem box28422_12_gram42_run : box28422_12_gram40_right.bind (run row28422Orientation.signs 17 0x6190b05164977692509195a392838271a9402130a074719092703270974073407320) = box28422_12_gram42_run0 :=
  box28422_12_gram42_run0_eq

private def box28422_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram42_run0 0 0 4 7 (-106214206428788) false).map Grid.toRows)
private def box28422_12_gram42_left : Option (Grid 12) := box28422_12_gram42_leftRows.map Grid.ofRows
private theorem box28422_12_gram42_left_eq : splitChild? row28422Orientation.signs box28422_12_gram42_run0 0 0 4 7 (-106214206428788) false = box28422_12_gram42_left := by decide +kernel

private def box28422_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram42_run0 0 0 4 7 (-106214206428788) true).map Grid.toRows)
private def box28422_12_gram42_right : Option (Grid 12) := box28422_12_gram42_rightRows.map Grid.ofRows
private theorem box28422_12_gram42_right_eq : splitChild? row28422Orientation.signs box28422_12_gram42_run0 0 0 4 7 (-106214206428788) true = box28422_12_gram42_right := by decide +kernel

private def box28422_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram42_left.bind (run row28422Orientation.signs 32 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5b084928360727642b43292718271ba906490a190a9402130421064976097b084a074807484932173769260727642b4329871b471927142703270974073407140))).map Grid.toRows)
private def box28422_12_gram43_run0 : Option (Grid 12) := box28422_12_gram43_run0Rows.map Grid.ofRows
private theorem box28422_12_gram43_run0_eq : (box28422_12_gram42_left.bind (run row28422Orientation.signs 32 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5b084928360727642b43292718271ba906490a190a9402130421064976097b084a074807484932173769260727642b4329871b471927142703270974073407140)) = box28422_12_gram43_run0 := by decide +kernel

private def box28422_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram43_run0.bind (run row28422Orientation.signs 32 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5))).map Grid.toRows)
private def box28422_12_gram43_run32 : Option (Grid 12) := box28422_12_gram43_run32Rows.map Grid.ofRows
private theorem box28422_12_gram43_run32_eq : (box28422_12_gram43_run0.bind (run row28422Orientation.signs 32 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5)) = box28422_12_gram43_run32 := by decide +kernel

private def box28422_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram43_run32.bind (run row28422Orientation.signs 10 0x718381b271b2b172b16282b1b781b281b296b1a5))).map Grid.toRows)
private def box28422_12_gram43_run64 : Option (Grid 12) := box28422_12_gram43_run64Rows.map Grid.ofRows
private theorem box28422_12_gram43_run64_eq : (box28422_12_gram43_run32.bind (run row28422Orientation.signs 10 0x718381b271b2b172b16282b1b781b281b296b1a5)) = box28422_12_gram43_run64 := by decide +kernel

private theorem box28422_12_gram43_run : box28422_12_gram42_left.bind (run row28422Orientation.signs 74 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5b084928360727642b43292718271ba906490a190a9402130421064976097b084a074807484932173769260727642b4329871b471927142703270974073407140) = box28422_12_gram43_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5b084928360727642b43292718271ba906490a190a9402130421064976097b084a074807484932173769260727642b4329871b471927142703270974073407140 box28422_12_gram43_run0_eq (run_from_eq row28422Orientation.signs 32 10 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5 box28422_12_gram43_run32_eq (box28422_12_gram43_run64_eq))

def box28422_12_gram43 : Tree 12 := .close 74 0x718381b271b2b172b16282b1b781b281b296b1a5b983b321ba90b296b1a5b062b091b061b921ba906097b296b1a5b06276326371b061b9a0ba9061976097b1a56072b0627642b061ba906490421061976097b1a5b084928360727642b43292718271ba906490a190a9402130421064976097b084a074807484932173769260727642b4329871b471927142703270974073407140
private theorem box28422_12_gram43_checked : box28422_12_gram43.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram43_run (by decide +kernel)

private def box28422_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram42_right.bind (run row28422Orientation.signs 32 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5b062b061ba9061976097b796b16565a36072b0627632b061a690a69763976197b1a5607276426490a190a94064976097a0742173607276427190927042709740))).map Grid.toRows)
private def box28422_12_gram44_run0 : Option (Grid 12) := box28422_12_gram44_run0Rows.map Grid.ofRows
private theorem box28422_12_gram44_run0_eq : (box28422_12_gram42_right.bind (run row28422Orientation.signs 32 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5b062b061ba9061976097b796b16565a36072b0627632b061a690a69763976197b1a5607276426490a190a94064976097a0742173607276427190927042709740)) = box28422_12_gram44_run0 := by decide +kernel

private def box28422_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram44_run0.bind (run row28422Orientation.signs 12 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5))).map Grid.toRows)
private def box28422_12_gram44_run32 : Option (Grid 12) := box28422_12_gram44_run32Rows.map Grid.ofRows
private theorem box28422_12_gram44_run32_eq : (box28422_12_gram44_run0.bind (run row28422Orientation.signs 12 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5)) = box28422_12_gram44_run32 := by decide +kernel

private theorem box28422_12_gram44_run : box28422_12_gram42_right.bind (run row28422Orientation.signs 44 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5b062b061ba9061976097b796b16565a36072b0627632b061a690a69763976197b1a5607276426490a190a94064976097a0742173607276427190927042709740) = box28422_12_gram44_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5b062b061ba9061976097b796b16565a36072b0627632b061a690a69763976197b1a5607276426490a190a94064976097a0742173607276427190927042709740 box28422_12_gram44_run0_eq (box28422_12_gram44_run32_eq)

def box28422_12_gram44 : Tree 12 := .close 44 0x972171909720921021b821b6b296b1a5b9718271ba90b1a5b062b061ba9061976097b796b16565a36072b0627632b061a690a69763976197b1a5607276426490a190a94064976097a0742173607276427190927042709740
private theorem box28422_12_gram44_checked : box28422_12_gram44.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram44_run (by decide +kernel)

def box28422_12_gram42 : Tree 12 := .split 17 0x6190b05164977692509195a392838271a9402130a074719092703270974073407320 4 7 (-106214206428788) box28422_12_gram43 box28422_12_gram44
private theorem box28422_12_gram42_checked : box28422_12_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram42_run box28422_12_gram42_left_eq box28422_12_gram42_right_eq box28422_12_gram43_checked box28422_12_gram44_checked

def box28422_12_gram40 : Tree 12 := .split 9 0xa0974231a9402130a097a974327097407340 0 7 (197215400650878) box28422_12_gram41 box28422_12_gram42
private theorem box28422_12_gram40_checked : box28422_12_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram40_run box28422_12_gram40_left_eq box28422_12_gram40_right_eq box28422_12_gram41_checked box28422_12_gram42_checked

private def box28422_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram39_right.bind (run row28422Orientation.signs 16 0x64934231a94063a9a697a0747692a9402130a0979276a9749270327097407340))).map Grid.toRows)
private def box28422_12_gram45_run0 : Option (Grid 12) := box28422_12_gram45_run0Rows.map Grid.ofRows
private theorem box28422_12_gram45_run0_eq : (box28422_12_gram39_right.bind (run row28422Orientation.signs 16 0x64934231a94063a9a697a0747692a9402130a0979276a9749270327097407340)) = box28422_12_gram45_run0 := by decide +kernel

private theorem box28422_12_gram45_run : box28422_12_gram39_right.bind (run row28422Orientation.signs 16 0x64934231a94063a9a697a0747692a9402130a0979276a9749270327097407340) = box28422_12_gram45_run0 :=
  box28422_12_gram45_run0_eq

private def box28422_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram45_run0 0 0 0 7 (197215400650878) false).map Grid.toRows)
private def box28422_12_gram45_left : Option (Grid 12) := box28422_12_gram45_leftRows.map Grid.ofRows
private theorem box28422_12_gram45_left_eq : splitChild? row28422Orientation.signs box28422_12_gram45_run0 0 0 0 7 (197215400650878) false = box28422_12_gram45_left := by decide +kernel

private def box28422_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram45_run0 0 0 0 7 (197215400650878) true).map Grid.toRows)
private def box28422_12_gram45_right : Option (Grid 12) := box28422_12_gram45_rightRows.map Grid.ofRows
private theorem box28422_12_gram45_right_eq : splitChild? row28422Orientation.signs box28422_12_gram45_run0 0 0 0 7 (197215400650878) true = box28422_12_gram45_right := by decide +kernel

private def box28422_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram45_left.bind (run row28422Orientation.signs 16 0x62909260609792766072769060976072763263a9a69776424270327097407340))).map Grid.toRows)
private def box28422_12_gram46_run0 : Option (Grid 12) := box28422_12_gram46_run0Rows.map Grid.ofRows
private theorem box28422_12_gram46_run0_eq : (box28422_12_gram45_left.bind (run row28422Orientation.signs 16 0x62909260609792766072769060976072763263a9a69776424270327097407340)) = box28422_12_gram46_run0 := by decide +kernel

private theorem box28422_12_gram46_run : box28422_12_gram45_left.bind (run row28422Orientation.signs 16 0x62909260609792766072769060976072763263a9a69776424270327097407340) = box28422_12_gram46_run0 :=
  box28422_12_gram46_run0_eq

def box28422_12_gram46 : Tree 12 := .close 16 0x62909260609792766072769060976072763263a9a69776424270327097407340
private theorem box28422_12_gram46_checked : box28422_12_gram46.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram46_run (by decide +kernel)

private def box28422_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram45_right.bind (run row28422Orientation.signs 32 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a690769071909760a9409720a097609752b6a276927665a3819360729871a69076906190a9409720a0976097927681936072763263a9a6977692987171909270327097407340))).map Grid.toRows)
private def box28422_12_gram47_run0 : Option (Grid 12) := box28422_12_gram47_run0Rows.map Grid.ofRows
private theorem box28422_12_gram47_run0_eq : (box28422_12_gram45_right.bind (run row28422Orientation.signs 32 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a690769071909760a9409720a097609752b6a276927665a3819360729871a69076906190a9409720a0976097927681936072763263a9a6977692987171909270327097407340)) = box28422_12_gram47_run0 := by decide +kernel

private def box28422_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram47_run0.bind (run row28422Orientation.signs 32 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a69076907190))).map Grid.toRows)
private def box28422_12_gram47_run32 : Option (Grid 12) := box28422_12_gram47_run32Rows.map Grid.ofRows
private theorem box28422_12_gram47_run32_eq : (box28422_12_gram47_run0.bind (run row28422Orientation.signs 32 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a69076907190)) = box28422_12_gram47_run32 := by decide +kernel

private def box28422_12_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram47_run32.bind (run row28422Orientation.signs 10 0xa951a1909560a94065b8a097609785b665a36072))).map Grid.toRows)
private def box28422_12_gram47_run64 : Option (Grid 12) := box28422_12_gram47_run64Rows.map Grid.ofRows
private theorem box28422_12_gram47_run64_eq : (box28422_12_gram47_run32.bind (run row28422Orientation.signs 10 0xa951a1909560a94065b8a097609785b665a36072)) = box28422_12_gram47_run64 := by decide +kernel

private theorem box28422_12_gram47_run : box28422_12_gram45_right.bind (run row28422Orientation.signs 74 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a690769071909760a9409720a097609752b6a276927665a3819360729871a69076906190a9409720a0976097927681936072763263a9a6977692987171909270327097407340) = box28422_12_gram47_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a690769071909760a9409720a097609752b6a276927665a3819360729871a69076906190a9409720a0976097927681936072763263a9a6977692987171909270327097407340 box28422_12_gram47_run0_eq (run_from_eq row28422Orientation.signs 32 10 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a69076907190 box28422_12_gram47_run32_eq (box28422_12_gram47_run64_eq))

def box28422_12_gram47 : Tree 12 := .close 74 0xa951a1909560a94065b8a097609785b665a360728532509186716371827152615061a651a69076906390a19071902190976092602160a94097206197a0976097927695a365a352a3819360729871a690769071909760a9409720a097609752b6a276927665a3819360729871a69076906190a9409720a0976097927681936072763263a9a6977692987171909270327097407340
private theorem box28422_12_gram47_checked : box28422_12_gram47.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram47_run (by decide +kernel)

def box28422_12_gram45 : Tree 12 := .split 16 0x64934231a94063a9a697a0747692a9402130a0979276a9749270327097407340 0 7 (197215400650878) box28422_12_gram46 box28422_12_gram47
private theorem box28422_12_gram45_checked : box28422_12_gram45.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram45_run box28422_12_gram45_left_eq box28422_12_gram45_right_eq box28422_12_gram46_checked box28422_12_gram47_checked

def box28422_12_gram39 : Tree 12 := .split 2 0x63907320 4 7 (-94839057151027) box28422_12_gram40 box28422_12_gram45
private theorem box28422_12_gram39_checked : box28422_12_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram39_run box28422_12_gram39_left_eq box28422_12_gram39_right_eq box28422_12_gram40_checked box28422_12_gram45_checked

def box28422_12_gram35 : Tree 12 := .split 1 0x42a7 0 7 (185840251373117) box28422_12_gram36 box28422_12_gram39
private theorem box28422_12_gram35_checked : box28422_12_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram35_run box28422_12_gram35_left_eq box28422_12_gram35_right_eq box28422_12_gram36_checked box28422_12_gram39_checked

private def box28422_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram34_right.bind (run row28422Orientation.signs 32 0x746242818271649071902190609471846492647260727642709197817481928142819871827171902190428084308130649792767184807484938193769270919781928198718271429071902190927671847692978171909740))).map Grid.toRows)
private def box28422_12_gram48_run0 : Option (Grid 12) := box28422_12_gram48_run0Rows.map Grid.ofRows
private theorem box28422_12_gram48_run0_eq : (box28422_12_gram34_right.bind (run row28422Orientation.signs 32 0x746242818271649071902190609471846492647260727642709197817481928142819871827171902190428084308130649792767184807484938193769270919781928198718271429071902190927671847692978171909740)) = box28422_12_gram48_run0 := by decide +kernel

private def box28422_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram48_run0.bind (run row28422Orientation.signs 13 0x7462428182716490719021906094718464926472607276427091))).map Grid.toRows)
private def box28422_12_gram48_run32 : Option (Grid 12) := box28422_12_gram48_run32Rows.map Grid.ofRows
private theorem box28422_12_gram48_run32_eq : (box28422_12_gram48_run0.bind (run row28422Orientation.signs 13 0x7462428182716490719021906094718464926472607276427091)) = box28422_12_gram48_run32 := by decide +kernel

private theorem box28422_12_gram48_run : box28422_12_gram34_right.bind (run row28422Orientation.signs 45 0x746242818271649071902190609471846492647260727642709197817481928142819871827171902190428084308130649792767184807484938193769270919781928198718271429071902190927671847692978171909740) = box28422_12_gram48_run32 :=
  run_from_eq row28422Orientation.signs 32 13 0x746242818271649071902190609471846492647260727642709197817481928142819871827171902190428084308130649792767184807484938193769270919781928198718271429071902190927671847692978171909740 box28422_12_gram48_run0_eq (box28422_12_gram48_run32_eq)

def box28422_12_gram48 : Tree 12 := .close 45 0x746242818271649071902190609471846492647260727642709197817481928142819871827171902190428084308130649792767184807484938193769270919781928198718271429071902190927671847692978171909740
private theorem box28422_12_gram48_checked : box28422_12_gram48.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram48_run (by decide +kernel)

def box28422_12_gram34 : Tree 12 := .split 6 0x978171909781719097407120 4 7 (-72088758595504) box28422_12_gram35 box28422_12_gram48
private theorem box28422_12_gram34_checked : box28422_12_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram34_run box28422_12_gram34_left_eq box28422_12_gram34_right_eq box28422_12_gram35_checked box28422_12_gram48_checked

def box28422_12_gram28 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box28422_12_gram29 box28422_12_gram34
theorem box28422_12_gram28_checked : box28422_12_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram28_run box28422_12_gram28_left_eq box28422_12_gram28_right_eq box28422_12_gram29_checked box28422_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
