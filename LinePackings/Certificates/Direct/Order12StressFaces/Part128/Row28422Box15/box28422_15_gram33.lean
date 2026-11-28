module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram32_left.bind (run row28422Orientation.signs 1 0x9781))).map Grid.toRows)
private def box28422_15_gram33_run0 : Option (Grid 12) := box28422_15_gram33_run0Rows.map Grid.ofRows
private theorem box28422_15_gram33_run0_eq : (box28422_15_gram32_left.bind (run row28422Orientation.signs 1 0x9781)) = box28422_15_gram33_run0 := by decide +kernel

private theorem box28422_15_gram33_run : box28422_15_gram32_left.bind (run row28422Orientation.signs 1 0x9781) = box28422_15_gram33_run0 :=
  box28422_15_gram33_run0_eq

private def box28422_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram33_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box28422_15_gram33_left : Option (Grid 12) := box28422_15_gram33_leftRows.map Grid.ofRows
private theorem box28422_15_gram33_left_eq : splitChild? row28422Orientation.signs box28422_15_gram33_run0 0 0 4 7 (-74831993377562) false = box28422_15_gram33_left := by decide +kernel

private def box28422_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram33_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box28422_15_gram33_right : Option (Grid 12) := box28422_15_gram33_rightRows.map Grid.ofRows
private theorem box28422_15_gram33_right_eq : splitChild? row28422Orientation.signs box28422_15_gram33_run0 0 0 4 7 (-74831993377562) true = box28422_15_gram33_right := by decide +kernel

private def box28422_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram33_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_15_gram34_run0 : Option (Grid 12) := box28422_15_gram34_run0Rows.map Grid.ofRows
private theorem box28422_15_gram34_run0_eq : (box28422_15_gram33_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_15_gram34_run0 := by decide +kernel

private theorem box28422_15_gram34_run : box28422_15_gram33_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_15_gram34_run0 :=
  box28422_15_gram34_run0_eq

private def box28422_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram34_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box28422_15_gram34_left : Option (Grid 12) := box28422_15_gram34_leftRows.map Grid.ofRows
private theorem box28422_15_gram34_left_eq : splitChild? row28422Orientation.signs box28422_15_gram34_run0 0 0 0 7 (142265425513499) false = box28422_15_gram34_left := by decide +kernel

private def box28422_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram34_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box28422_15_gram34_right : Option (Grid 12) := box28422_15_gram34_rightRows.map Grid.ofRows
private theorem box28422_15_gram34_right_eq : splitChild? row28422Orientation.signs box28422_15_gram34_run0 0 0 0 7 (142265425513499) true = box28422_15_gram34_right := by decide +kernel

private def box28422_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram34_left.bind (run row28422Orientation.signs 18 0x8074849380739871734197a074a0a940a097a940a09771a4a194a094a974719097407340))).map Grid.toRows)
private def box28422_15_gram35_run0 : Option (Grid 12) := box28422_15_gram35_run0Rows.map Grid.ofRows
private theorem box28422_15_gram35_run0_eq : (box28422_15_gram34_left.bind (run row28422Orientation.signs 18 0x8074849380739871734197a074a0a940a097a940a09771a4a194a094a974719097407340)) = box28422_15_gram35_run0 := by decide +kernel

private theorem box28422_15_gram35_run : box28422_15_gram34_left.bind (run row28422Orientation.signs 18 0x8074849380739871734197a074a0a940a097a940a09771a4a194a094a974719097407340) = box28422_15_gram35_run0 :=
  box28422_15_gram35_run0_eq

def box28422_15_gram35 : Tree 12 := .close 18 0x8074849380739871734197a074a0a940a097a940a09771a4a194a094a974719097407340
private theorem box28422_15_gram35_checked : box28422_15_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram35_run (by decide +kernel)

private def box28422_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram34_right.bind (run row28422Orientation.signs 1 0x6072))).map Grid.toRows)
private def box28422_15_gram36_run0 : Option (Grid 12) := box28422_15_gram36_run0Rows.map Grid.ofRows
private theorem box28422_15_gram36_run0_eq : (box28422_15_gram34_right.bind (run row28422Orientation.signs 1 0x6072)) = box28422_15_gram36_run0 := by decide +kernel

private theorem box28422_15_gram36_run : box28422_15_gram34_right.bind (run row28422Orientation.signs 1 0x6072) = box28422_15_gram36_run0 :=
  box28422_15_gram36_run0_eq

private def box28422_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram36_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box28422_15_gram36_left : Option (Grid 12) := box28422_15_gram36_leftRows.map Grid.ofRows
private theorem box28422_15_gram36_left_eq : splitChild? row28422Orientation.signs box28422_15_gram36_run0 0 0 4 7 (-97309804089542) false = box28422_15_gram36_left := by decide +kernel

private def box28422_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram36_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box28422_15_gram36_right : Option (Grid 12) := box28422_15_gram36_rightRows.map Grid.ofRows
private theorem box28422_15_gram36_right_eq : splitChild? row28422Orientation.signs box28422_15_gram36_run0 0 0 4 7 (-97309804089542) true = box28422_15_gram36_right := by decide +kernel

private def box28422_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram36_left.bind (run row28422Orientation.signs 32 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a554a350a3a893b06254a1ba90a190a940a340762060a9a697a097b0877692b062a091b78171909270a94060a9a697a097927697a471a4a194a974769292709740))).map Grid.toRows)
private def box28422_15_gram37_run0 : Option (Grid 12) := box28422_15_gram37_run0Rows.map Grid.ofRows
private theorem box28422_15_gram37_run0_eq : (box28422_15_gram36_left.bind (run row28422Orientation.signs 32 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a554a350a3a893b06254a1ba90a190a940a340762060a9a697a097b0877692b062a091b78171909270a94060a9a697a097927697a471a4a194a974769292709740)) = box28422_15_gram37_run0 := by decide +kernel

private def box28422_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram37_run0.bind (run row28422Orientation.signs 32 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a5))).map Grid.toRows)
private def box28422_15_gram37_run32 : Option (Grid 12) := box28422_15_gram37_run32Rows.map Grid.ofRows
private theorem box28422_15_gram37_run32_eq : (box28422_15_gram37_run0.bind (run row28422Orientation.signs 32 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a5)) = box28422_15_gram37_run32 := by decide +kernel

private def box28422_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram37_run32.bind (run row28422Orientation.signs 1 0x9051))).map Grid.toRows)
private def box28422_15_gram37_run64 : Option (Grid 12) := box28422_15_gram37_run64Rows.map Grid.ofRows
private theorem box28422_15_gram37_run64_eq : (box28422_15_gram37_run32.bind (run row28422Orientation.signs 1 0x9051)) = box28422_15_gram37_run64 := by decide +kernel

private theorem box28422_15_gram37_run : box28422_15_gram36_left.bind (run row28422Orientation.signs 65 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a554a350a3a893b06254a1ba90a190a940a340762060a9a697a097b0877692b062a091b78171909270a94060a9a697a097927697a471a4a194a974769292709740) = box28422_15_gram37_run64 :=
  run_from_eq row28422Orientation.signs 32 33 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a554a350a3a893b06254a1ba90a190a940a340762060a9a697a097b0877692b062a091b78171909270a94060a9a697a097927697a471a4a194a974769292709740 box28422_15_gram37_run0_eq (run_from_eq row28422Orientation.signs 32 1 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a5 box28422_15_gram37_run32_eq (box28422_15_gram37_run64_eq))

def box28422_15_gram37 : Tree 12 := .close 65 0x905150a995b665a3a653b9715341a34063a9b7a8a697a097b1a554a3a893a65354a1ba515341ba90a190a9409740a3407620951063a970a960a998a7a697a097b1a554a350a3a893b06254a1ba90a190a940a340762060a9a697a097b0877692b062a091b78171909270a94060a9a697a097927697a471a4a194a974769292709740
private theorem box28422_15_gram37_checked : box28422_15_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram37_run (by decide +kernel)

private def box28422_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram36_right.bind (run row28422Orientation.signs 32 0xa1b5ba63a632a1903280a940a34063a9b398b198a697a087a974a874a274b982764292718271a841719097807480428021808270843081309810a1977184a97481748074807382717190427097407340))).map Grid.toRows)
private def box28422_15_gram38_run0 : Option (Grid 12) := box28422_15_gram38_run0Rows.map Grid.ofRows
private theorem box28422_15_gram38_run0_eq : (box28422_15_gram36_right.bind (run row28422Orientation.signs 32 0xa1b5ba63a632a1903280a940a34063a9b398b198a697a087a974a874a274b982764292718271a841719097807480428021808270843081309810a1977184a97481748074807382717190427097407340)) = box28422_15_gram38_run0 := by decide +kernel

private def box28422_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram38_run0.bind (run row28422Orientation.signs 8 0xa1b5ba63a632a1903280a940a34063a9))).map Grid.toRows)
private def box28422_15_gram38_run32 : Option (Grid 12) := box28422_15_gram38_run32Rows.map Grid.ofRows
private theorem box28422_15_gram38_run32_eq : (box28422_15_gram38_run0.bind (run row28422Orientation.signs 8 0xa1b5ba63a632a1903280a940a34063a9)) = box28422_15_gram38_run32 := by decide +kernel

private theorem box28422_15_gram38_run : box28422_15_gram36_right.bind (run row28422Orientation.signs 40 0xa1b5ba63a632a1903280a940a34063a9b398b198a697a087a974a874a274b982764292718271a841719097807480428021808270843081309810a1977184a97481748074807382717190427097407340) = box28422_15_gram38_run32 :=
  run_from_eq row28422Orientation.signs 32 8 0xa1b5ba63a632a1903280a940a34063a9b398b198a697a087a974a874a274b982764292718271a841719097807480428021808270843081309810a1977184a97481748074807382717190427097407340 box28422_15_gram38_run0_eq (box28422_15_gram38_run32_eq)

def box28422_15_gram38 : Tree 12 := .close 40 0xa1b5ba63a632a1903280a940a34063a9b398b198a697a087a974a874a274b982764292718271a841719097807480428021808270843081309810a1977184a97481748074807382717190427097407340
private theorem box28422_15_gram38_checked : box28422_15_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram38_run (by decide +kernel)

def box28422_15_gram36 : Tree 12 := .split 1 0x6072 4 7 (-97309804089542) box28422_15_gram37 box28422_15_gram38
private theorem box28422_15_gram36_checked : box28422_15_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram36_run box28422_15_gram36_left_eq box28422_15_gram36_right_eq box28422_15_gram37_checked box28422_15_gram38_checked

def box28422_15_gram34 : Tree 12 := .split 1 0x97a4 0 7 (142265425513499) box28422_15_gram35 box28422_15_gram36
private theorem box28422_15_gram34_checked : box28422_15_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram34_run box28422_15_gram34_left_eq box28422_15_gram34_right_eq box28422_15_gram35_checked box28422_15_gram36_checked

private def box28422_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram33_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_15_gram39_run0 : Option (Grid 12) := box28422_15_gram39_run0Rows.map Grid.ofRows
private theorem box28422_15_gram39_run0_eq : (box28422_15_gram33_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_15_gram39_run0 := by decide +kernel

private theorem box28422_15_gram39_run : box28422_15_gram33_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_15_gram39_run0 :=
  box28422_15_gram39_run0_eq

def box28422_15_gram39 : Tree 12 := .close 2 0x70848074
private theorem box28422_15_gram39_checked : box28422_15_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram39_run (by decide +kernel)

def box28422_15_gram33 : Tree 12 := .split 1 0x9781 4 7 (-74831993377562) box28422_15_gram34 box28422_15_gram39
theorem box28422_15_gram33_checked : box28422_15_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram33_run box28422_15_gram33_left_eq box28422_15_gram33_right_eq box28422_15_gram34_checked box28422_15_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
