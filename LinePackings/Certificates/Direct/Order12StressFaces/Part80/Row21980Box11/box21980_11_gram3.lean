module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram2_left.bind (run row21980Orientation.signs 29 0xb39663b9b693b352b251b641b396b1a5a165b693653163b9b396b693b352b251b641b396b1a5a165653163b9b352b251b641b1a5a16565816351))).map Grid.toRows)
private def box21980_11_gram3_run0 : Option (Grid 12) := box21980_11_gram3_run0Rows.map Grid.ofRows
private theorem box21980_11_gram3_run0_eq : (box21980_11_gram2_left.bind (run row21980Orientation.signs 29 0xb39663b9b693b352b251b641b396b1a5a165b693653163b9b396b693b352b251b641b396b1a5a165653163b9b352b251b641b1a5a16565816351)) = box21980_11_gram3_run0 := by decide +kernel

private theorem box21980_11_gram3_run : box21980_11_gram2_left.bind (run row21980Orientation.signs 29 0xb39663b9b693b352b251b641b396b1a5a165b693653163b9b396b693b352b251b641b396b1a5a165653163b9b352b251b641b1a5a16565816351) = box21980_11_gram3_run0 :=
  box21980_11_gram3_run0_eq

private def box21980_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram3_run0 0 0 1 6 (-144263728647795) false).map Grid.toRows)
private def box21980_11_gram3_left : Option (Grid 12) := box21980_11_gram3_leftRows.map Grid.ofRows
private theorem box21980_11_gram3_left_eq : splitChild? row21980Orientation.signs box21980_11_gram3_run0 0 0 1 6 (-144263728647795) false = box21980_11_gram3_left := by decide +kernel

private def box21980_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram3_run0 0 0 1 6 (-144263728647795) true).map Grid.toRows)
private def box21980_11_gram3_right : Option (Grid 12) := box21980_11_gram3_rightRows.map Grid.ofRows
private theorem box21980_11_gram3_right_eq : splitChild? row21980Orientation.signs box21980_11_gram3_run0 0 0 1 6 (-144263728647795) true = box21980_11_gram3_right := by decide +kernel

private def box21980_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram3_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_11_gram4_run0 : Option (Grid 12) := box21980_11_gram4_run0Rows.map Grid.ofRows
private theorem box21980_11_gram4_run0_eq : (box21980_11_gram3_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_11_gram4_run0 := by decide +kernel

private theorem box21980_11_gram4_run : box21980_11_gram3_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_11_gram4_run0 :=
  box21980_11_gram4_run0_eq

def box21980_11_gram4 : Tree 12 := .close 1 0x6021
private theorem box21980_11_gram4_checked : box21980_11_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram4_run (by decide +kernel)

private def box21980_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram3_right.bind (run row21980Orientation.signs 32 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096b4a5b365b06590434051b641543194b0b6909460b096b4a5b1a5a165b065b693b043904394614361435140516531543163b9b396b693916354614361b6416031))).map Grid.toRows)
private def box21980_11_gram5_run0 : Option (Grid 12) := box21980_11_gram5_run0Rows.map Grid.ofRows
private theorem box21980_11_gram5_run0_eq : (box21980_11_gram3_right.bind (run row21980Orientation.signs 32 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096b4a5b365b06590434051b641543194b0b6909460b096b4a5b1a5a165b065b693b043904394614361435140516531543163b9b396b693916354614361b6416031)) = box21980_11_gram5_run0 := by decide +kernel

private def box21980_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram5_run0.bind (run row21980Orientation.signs 18 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096))).map Grid.toRows)
private def box21980_11_gram5_run32 : Option (Grid 12) := box21980_11_gram5_run32Rows.map Grid.ofRows
private theorem box21980_11_gram5_run32_eq : (box21980_11_gram5_run0.bind (run row21980Orientation.signs 18 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096)) = box21980_11_gram5_run32 := by decide +kernel

private theorem box21980_11_gram5_run : box21980_11_gram3_right.bind (run row21980Orientation.signs 50 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096b4a5b365b06590434051b641543194b0b6909460b096b4a5b1a5a165b065b693b043904394614361435140516531543163b9b396b693916354614361b6416031) = box21980_11_gram5_run32 :=
  run_from_eq row21980Orientation.signs 32 18 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096b4a5b365b06590434051b641543194b0b6909460b096b4a5b1a5a165b065b693b043904394614361435140516531543163b9b396b693916354614361b6416031 box21980_11_gram5_run0_eq (box21980_11_gram5_run32_eq)

def box21980_11_gram5 : Tree 12 := .close 50 0x60b5b69595b4b0949563946354639043506253614361653194b0b490946063b995b6b096b4a5b365b06590434051b641543194b0b6909460b096b4a5b1a5a165b065b693b043904394614361435140516531543163b9b396b693916354614361b6416031
private theorem box21980_11_gram5_checked : box21980_11_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram5_run (by decide +kernel)

def box21980_11_gram3 : Tree 12 := .split 29 0xb39663b9b693b352b251b641b396b1a5a165b693653163b9b396b693b352b251b641b396b1a5a165653163b9b352b251b641b1a5a16565816351 1 6 (-144263728647795) box21980_11_gram4 box21980_11_gram5
theorem box21980_11_gram3_checked : box21980_11_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram3_run box21980_11_gram3_left_eq box21980_11_gram3_right_eq box21980_11_gram4_checked box21980_11_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
