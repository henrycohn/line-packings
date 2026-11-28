module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9686_5_start : Option (Grid 12) := box9686_5_startRows.map Grid.ofRows
private theorem box9686_5_start_eq : (some (angleStart row9686Pattern row9686Cuts (208959985835573, 209329421742506))) = box9686_5_start := by decide +kernel

private def box9686_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_start.bind (run row9686Orientation.signs 17 0x74a9403143804310a497ba7540314380431075ba74a94031438074a643a672a64021))).map Grid.toRows)
private def box9686_5_gram0_run0 : Option (Grid 12) := box9686_5_gram0_run0Rows.map Grid.ofRows
private theorem box9686_5_gram0_run0_eq : (box9686_5_start.bind (run row9686Orientation.signs 17 0x74a9403143804310a497ba7540314380431075ba74a94031438074a643a672a64021)) = box9686_5_gram0_run0 := by decide +kernel

private theorem box9686_5_gram0_run : box9686_5_start.bind (run row9686Orientation.signs 17 0x74a9403143804310a497ba7540314380431075ba74a94031438074a643a672a64021) = box9686_5_gram0_run0 :=
  box9686_5_gram0_run0_eq

private def box9686_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_5_gram0_run0 0 0 3 4 (100090057590472) false).map Grid.toRows)
private def box9686_5_gram0_left : Option (Grid 12) := box9686_5_gram0_leftRows.map Grid.ofRows
private theorem box9686_5_gram0_left_eq : splitChild? row9686Orientation.signs box9686_5_gram0_run0 0 0 3 4 (100090057590472) false = box9686_5_gram0_left := by decide +kernel

private def box9686_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_5_gram0_run0 0 0 3 4 (100090057590472) true).map Grid.toRows)
private def box9686_5_gram0_right : Option (Grid 12) := box9686_5_gram0_rightRows.map Grid.ofRows
private theorem box9686_5_gram0_right_eq : splitChild? row9686Orientation.signs box9686_5_gram0_run0 0 0 3 4 (100090057590472) true = box9686_5_gram0_right := by decide +kernel

private def box9686_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram0_left.bind (run row9686Orientation.signs 32 0x82b68642b271213082b68642b27182403240213040314380b1844031438040314380324074a9a497b47670834031438074a9a49787b38231403143803240214074a9a49781438241403121403210))).map Grid.toRows)
private def box9686_5_gram1_run0 : Option (Grid 12) := box9686_5_gram1_run0Rows.map Grid.ofRows
private theorem box9686_5_gram1_run0_eq : (box9686_5_gram0_left.bind (run row9686Orientation.signs 32 0x82b68642b271213082b68642b27182403240213040314380b1844031438040314380324074a9a497b47670834031438074a9a49787b38231403143803240214074a9a49781438241403121403210)) = box9686_5_gram1_run0 := by decide +kernel

private def box9686_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram1_run0.bind (run row9686Orientation.signs 7 0x82b68642b271213082b68642b271))).map Grid.toRows)
private def box9686_5_gram1_run32 : Option (Grid 12) := box9686_5_gram1_run32Rows.map Grid.ofRows
private theorem box9686_5_gram1_run32_eq : (box9686_5_gram1_run0.bind (run row9686Orientation.signs 7 0x82b68642b271213082b68642b271)) = box9686_5_gram1_run32 := by decide +kernel

private theorem box9686_5_gram1_run : box9686_5_gram0_left.bind (run row9686Orientation.signs 39 0x82b68642b271213082b68642b27182403240213040314380b1844031438040314380324074a9a497b47670834031438074a9a49787b38231403143803240214074a9a49781438241403121403210) = box9686_5_gram1_run32 :=
  run_from_eq row9686Orientation.signs 32 7 0x82b68642b271213082b68642b27182403240213040314380b1844031438040314380324074a9a497b47670834031438074a9a49787b38231403143803240214074a9a49781438241403121403210 box9686_5_gram1_run0_eq (box9686_5_gram1_run32_eq)

private def box9686_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_5_gram1_run32 0 0 4 7 (-94726892736503) false).map Grid.toRows)
private def box9686_5_gram1_left : Option (Grid 12) := box9686_5_gram1_leftRows.map Grid.ofRows
private theorem box9686_5_gram1_left_eq : splitChild? row9686Orientation.signs box9686_5_gram1_run32 0 0 4 7 (-94726892736503) false = box9686_5_gram1_left := by decide +kernel

private def box9686_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_5_gram1_run32 0 0 4 7 (-94726892736503) true).map Grid.toRows)
private def box9686_5_gram1_right : Option (Grid 12) := box9686_5_gram1_rightRows.map Grid.ofRows
private theorem box9686_5_gram1_right_eq : splitChild? row9686Orientation.signs box9686_5_gram1_run32 0 0 4 7 (-94726892736503) true = box9686_5_gram1_right := by decide +kernel

private def box9686_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram1_left.bind (run row9686Orientation.signs 32 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba74a9a697a49782b6a2b5ba75b28496748674a074ba64864275ba74a9a697a49782b6b47696748674b274ba647264864274a9a697a497b48782b6967486748642))).map Grid.toRows)
private def box9686_5_gram2_run0 : Option (Grid 12) := box9686_5_gram2_run0Rows.map Grid.ofRows
private theorem box9686_5_gram2_run0_eq : (box9686_5_gram1_left.bind (run row9686Orientation.signs 32 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba74a9a697a49782b6a2b5ba75b28496748674a074ba64864275ba74a9a697a49782b6b47696748674b274ba647264864274a9a697a497b48782b6967486748642)) = box9686_5_gram2_run0 := by decide +kernel

private def box9686_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram2_run0.bind (run row9686Orientation.signs 32 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba))).map Grid.toRows)
private def box9686_5_gram2_run32 : Option (Grid 12) := box9686_5_gram2_run32Rows.map Grid.ofRows
private theorem box9686_5_gram2_run32_eq : (box9686_5_gram2_run0.bind (run row9686Orientation.signs 32 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba)) = box9686_5_gram2_run32 := by decide +kernel

private def box9686_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram2_run32.bind (run row9686Orientation.signs 3 0xb0a6a0b5ba75))).map Grid.toRows)
private def box9686_5_gram2_run64 : Option (Grid 12) := box9686_5_gram2_run64Rows.map Grid.ofRows
private theorem box9686_5_gram2_run64_eq : (box9686_5_gram2_run32.bind (run row9686Orientation.signs 3 0xb0a6a0b5ba75)) = box9686_5_gram2_run64 := by decide +kernel

private theorem box9686_5_gram2_run : box9686_5_gram1_left.bind (run row9686Orientation.signs 67 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba74a9a697a49782b6a2b5ba75b28496748674a074ba64864275ba74a9a697a49782b6b47696748674b274ba647264864274a9a697a497b48782b6967486748642) = box9686_5_gram2_run64 :=
  run_from_eq row9686Orientation.signs 32 35 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba74a9a697a49782b6a2b5ba75b28496748674a074ba64864275ba74a9a697a49782b6b47696748674b274ba647264864274a9a697a497b48782b6967486748642 box9686_5_gram2_run0_eq (run_from_eq row9686Orientation.signs 32 3 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba box9686_5_gram2_run32_eq (box9686_5_gram2_run64_eq))

def box9686_5_gram2 : Tree 12 := .close 67 0xb0a6a0b5ba7560a4b084ba64a0738043b4a243a260a250a2b062a342a0424031a240324075ba43a7a697a49742a6a2b5ba7570a460a4b2849674ba64a043b4a2a342a04275ba74a9a697a49782b6a2b5ba75b28496748674a074ba64864275ba74a9a697a49782b6b47696748674b274ba647264864274a9a697a497b48782b6967486748642
private theorem box9686_5_gram2_checked : box9686_5_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_5_gram2_run (by decide +kernel)

private def box9686_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram1_right.bind (run row9686Orientation.signs 29 0x40b88043b0624031b29843a782b6927660a4a0738642a342a04272a6a2b5b284a074ba64b96470427032a69782b6b476a47696748674b2747264))).map Grid.toRows)
private def box9686_5_gram3_run0 : Option (Grid 12) := box9686_5_gram3_run0Rows.map Grid.ofRows
private theorem box9686_5_gram3_run0_eq : (box9686_5_gram1_right.bind (run row9686Orientation.signs 29 0x40b88043b0624031b29843a782b6927660a4a0738642a342a04272a6a2b5b284a074ba64b96470427032a69782b6b476a47696748674b2747264)) = box9686_5_gram3_run0 := by decide +kernel

private theorem box9686_5_gram3_run : box9686_5_gram1_right.bind (run row9686Orientation.signs 29 0x40b88043b0624031b29843a782b6927660a4a0738642a342a04272a6a2b5b284a074ba64b96470427032a69782b6b476a47696748674b2747264) = box9686_5_gram3_run0 :=
  box9686_5_gram3_run0_eq

def box9686_5_gram3 : Tree 12 := .close 29 0x40b88043b0624031b29843a782b6927660a4a0738642a342a04272a6a2b5b284a074ba64b96470427032a69782b6b476a47696748674b2747264
private theorem box9686_5_gram3_checked : box9686_5_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_5_gram3_run (by decide +kernel)

def box9686_5_gram1 : Tree 12 := .split 39 0x82b68642b271213082b68642b27182403240213040314380b1844031438040314380324074a9a497b47670834031438074a9a49787b38231403143803240214074a9a49781438241403121403210 4 7 (-94726892736503) box9686_5_gram2 box9686_5_gram3
private theorem box9686_5_gram1_checked : box9686_5_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_5_gram1_run box9686_5_gram1_left_eq box9686_5_gram1_right_eq box9686_5_gram2_checked box9686_5_gram3_checked

private def box9686_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_5_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210))).map Grid.toRows)
private def box9686_5_gram4_run0 : Option (Grid 12) := box9686_5_gram4_run0Rows.map Grid.ofRows
private theorem box9686_5_gram4_run0_eq : (box9686_5_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210)) = box9686_5_gram4_run0 := by decide +kernel

private theorem box9686_5_gram4_run : box9686_5_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210) = box9686_5_gram4_run0 :=
  box9686_5_gram4_run0_eq

def box9686_5_gram4 : Tree 12 := .close 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210
private theorem box9686_5_gram4_checked : box9686_5_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_5_gram4_run (by decide +kernel)

def box9686_5_gram0 : Tree 12 := .split 17 0x74a9403143804310a497ba7540314380431075ba74a94031438074a643a672a64021 3 4 (100090057590472) box9686_5_gram1 box9686_5_gram4
private theorem box9686_5_gram0_checked : box9686_5_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_5_start = true :=
  Tree.checkToFrom_split_eq box9686_5_gram0_run box9686_5_gram0_left_eq box9686_5_gram0_right_eq box9686_5_gram1_checked box9686_5_gram4_checked

def box9686_5 : CoherenceTree 12 := .box box9686_5_gram0

theorem box9686_5_checked : box9686_5.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9686_5_gram0)
    box9686_5_start_eq box9686_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
