module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21897_14_start : Option (Grid 12) := box21897_14_startRows.map Grid.ofRows
private theorem box21897_14_start_eq : (some (angleStart row21897Pattern row21897Cuts (208959985835573, 209329421742506))) = box21897_14_start := by decide +kernel

private def box21897_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_start.bind (run row21897Orientation.signs 30 0x73852153537121303210738521535371213032107385718521857581857153718271b75180515021213032107385718521858175a1b4827173512130))).map Grid.toRows)
private def box21897_14_gram0_run0 : Option (Grid 12) := box21897_14_gram0_run0Rows.map Grid.ofRows
private theorem box21897_14_gram0_run0_eq : (box21897_14_start.bind (run row21897Orientation.signs 30 0x73852153537121303210738521535371213032107385718521857581857153718271b75180515021213032107385718521858175a1b4827173512130)) = box21897_14_gram0_run0 := by decide +kernel

private theorem box21897_14_gram0_run : box21897_14_start.bind (run row21897Orientation.signs 30 0x73852153537121303210738521535371213032107385718521857581857153718271b75180515021213032107385718521858175a1b4827173512130) = box21897_14_gram0_run0 :=
  box21897_14_gram0_run0_eq

private def box21897_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram0_run0 0 0 1 10 (125063208261021) false).map Grid.toRows)
private def box21897_14_gram0_left : Option (Grid 12) := box21897_14_gram0_leftRows.map Grid.ofRows
private theorem box21897_14_gram0_left_eq : splitChild? row21897Orientation.signs box21897_14_gram0_run0 0 0 1 10 (125063208261021) false = box21897_14_gram0_left := by decide +kernel

private def box21897_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram0_run0 0 0 1 10 (125063208261021) true).map Grid.toRows)
private def box21897_14_gram0_right : Option (Grid 12) := box21897_14_gram0_rightRows.map Grid.ofRows
private theorem box21897_14_gram0_right_eq : splitChild? row21897Orientation.signs box21897_14_gram0_run0 0 0 1 10 (125063208261021) true = box21897_14_gram0_right := by decide +kernel

private def box21897_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram0_left.bind (run row21897Orientation.signs 32 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a57385a17565a471a461a4a674a1742173b35275327132b7a154a1b2a15371a761a75173512130321061a521a571a461a4a674a174765454a1a751a74121303210))).map Grid.toRows)
private def box21897_14_gram1_run0 : Option (Grid 12) := box21897_14_gram1_run0Rows.map Grid.ofRows
private theorem box21897_14_gram1_run0_eq : (box21897_14_gram0_left.bind (run row21897Orientation.signs 32 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a57385a17565a471a461a4a674a1742173b35275327132b7a154a1b2a15371a761a75173512130321061a521a571a461a4a674a174765454a1a751a74121303210)) = box21897_14_gram1_run0 := by decide +kernel

private def box21897_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram1_run0.bind (run row21897Orientation.signs 28 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a5))).map Grid.toRows)
private def box21897_14_gram1_run32 : Option (Grid 12) := box21897_14_gram1_run32Rows.map Grid.ofRows
private theorem box21897_14_gram1_run32_eq : (box21897_14_gram1_run0.bind (run row21897Orientation.signs 28 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a5)) = box21897_14_gram1_run32 := by decide +kernel

private theorem box21897_14_gram1_run : box21897_14_gram0_left.bind (run row21897Orientation.signs 60 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a57385a17565a471a461a4a674a1742173b35275327132b7a154a1b2a15371a761a75173512130321061a521a571a461a4a674a174765454a1a751a74121303210) = box21897_14_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 28 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a57385a17565a471a461a4a674a1742173b35275327132b7a154a1b2a15371a761a75173512130321061a521a571a461a4a674a174765454a1a751a74121303210 box21897_14_gram1_run0_eq (box21897_14_gram1_run32_eq)

def box21897_14_gram1 : Tree 12 := .close 60 0x3196917697b5b765976571a461a4a6747654b693956391636372b3527532b7a154a1b2a1b3715371a761a75165417321321063b9b6a5b1a57385a17565a471a461a4a674a1742173b35275327132b7a154a1b2a15371a761a75173512130321061a521a571a461a4a674a174765454a1a751a74121303210
private theorem box21897_14_gram1_checked : box21897_14_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_14_gram1_run (by decide +kernel)

private def box21897_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram0_right.bind (run row21897Orientation.signs 5 0x7640a75170318253a781))).map Grid.toRows)
private def box21897_14_gram2_run0 : Option (Grid 12) := box21897_14_gram2_run0Rows.map Grid.ofRows
private theorem box21897_14_gram2_run0_eq : (box21897_14_gram0_right.bind (run row21897Orientation.signs 5 0x7640a75170318253a781)) = box21897_14_gram2_run0 := by decide +kernel

private theorem box21897_14_gram2_run : box21897_14_gram0_right.bind (run row21897Orientation.signs 5 0x7640a75170318253a781) = box21897_14_gram2_run0 :=
  box21897_14_gram2_run0_eq

private def box21897_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram2_run0 0 0 3 10 (-63338826695278) false).map Grid.toRows)
private def box21897_14_gram2_left : Option (Grid 12) := box21897_14_gram2_leftRows.map Grid.ofRows
private theorem box21897_14_gram2_left_eq : splitChild? row21897Orientation.signs box21897_14_gram2_run0 0 0 3 10 (-63338826695278) false = box21897_14_gram2_left := by decide +kernel

private def box21897_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram2_run0 0 0 3 10 (-63338826695278) true).map Grid.toRows)
private def box21897_14_gram2_right : Option (Grid 12) := box21897_14_gram2_rightRows.map Grid.ofRows
private theorem box21897_14_gram2_right_eq : splitChild? row21897Orientation.signs box21897_14_gram2_run0 0 0 3 10 (-63338826695278) true = box21897_14_gram2_right := by decide +kernel

private def box21897_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram2_left.bind (run row21897Orientation.signs 11 0x70535371503121303210738521535371321071a4a153))).map Grid.toRows)
private def box21897_14_gram3_run0 : Option (Grid 12) := box21897_14_gram3_run0Rows.map Grid.ofRows
private theorem box21897_14_gram3_run0_eq : (box21897_14_gram2_left.bind (run row21897Orientation.signs 11 0x70535371503121303210738521535371321071a4a153)) = box21897_14_gram3_run0 := by decide +kernel

private theorem box21897_14_gram3_run : box21897_14_gram2_left.bind (run row21897Orientation.signs 11 0x70535371503121303210738521535371321071a4a153) = box21897_14_gram3_run0 :=
  box21897_14_gram3_run0_eq

private def box21897_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram3_run0 0 0 1 10 (144905274355623) false).map Grid.toRows)
private def box21897_14_gram3_left : Option (Grid 12) := box21897_14_gram3_leftRows.map Grid.ofRows
private theorem box21897_14_gram3_left_eq : splitChild? row21897Orientation.signs box21897_14_gram3_run0 0 0 1 10 (144905274355623) false = box21897_14_gram3_left := by decide +kernel

private def box21897_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram3_run0 0 0 1 10 (144905274355623) true).map Grid.toRows)
private def box21897_14_gram3_right : Option (Grid 12) := box21897_14_gram3_rightRows.map Grid.ofRows
private theorem box21897_14_gram3_right_eq : splitChild? row21897Orientation.signs box21897_14_gram3_run0 0 0 1 10 (144905274355623) true = box21897_14_gram3_right := by decide +kernel

private def box21897_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram3_left.bind (run row21897Orientation.signs 32 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9b09465a3217390436372b052b251a9b0a9609460b640213032106072b0524351b251b051405121303210b4a5b3a5b1a521a570a4a674765454a1a751a351a051))).map Grid.toRows)
private def box21897_14_gram4_run0 : Option (Grid 12) := box21897_14_gram4_run0Rows.map Grid.ofRows
private theorem box21897_14_gram4_run0_eq : (box21897_14_gram3_left.bind (run row21897Orientation.signs 32 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9b09465a3217390436372b052b251a9b0a9609460b640213032106072b0524351b251b051405121303210b4a5b3a5b1a521a570a4a674765454a1a751a351a051)) = box21897_14_gram4_run0 := by decide +kernel

private def box21897_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram4_run0.bind (run row21897Orientation.signs 22 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9))).map Grid.toRows)
private def box21897_14_gram4_run32 : Option (Grid 12) := box21897_14_gram4_run32Rows.map Grid.ofRows
private theorem box21897_14_gram4_run32_eq : (box21897_14_gram4_run0.bind (run row21897Orientation.signs 22 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9)) = box21897_14_gram4_run32 := by decide +kernel

private theorem box21897_14_gram4_run : box21897_14_gram3_left.bind (run row21897Orientation.signs 54 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9b09465a3217390436372b052b251a9b0a9609460b640213032106072b0524351b251b051405121303210b4a5b3a5b1a521a570a4a674765454a1a751a351a051) = box21897_14_gram4_run32 :=
  run_from_eq row21897Orientation.signs 32 22 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9b09465a3217390436372b052b251a9b0a9609460b640213032106072b0524351b251b051405121303210b4a5b3a5b1a521a570a4a674765454a1a751a351a051 box21897_14_gram4_run0_eq (box21897_14_gram4_run32_eq)

def box21897_14_gram4 : Tree 12 := .close 54 0xa396a9b5637565939563637276326590321095ba63b9a9b52173956390436372a9609460b640321095ba63b9b09465a3217390436372b052b251a9b0a9609460b640213032106072b0524351b251b051405121303210b4a5b3a5b1a521a570a4a674765454a1a751a351a051
private theorem box21897_14_gram4_checked : box21897_14_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box21897_14_gram4_run (by decide +kernel)

private def box21897_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram3_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_14_gram5_run0 : Option (Grid 12) := box21897_14_gram5_run0Rows.map Grid.ofRows
private theorem box21897_14_gram5_run0_eq : (box21897_14_gram3_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_14_gram5_run0 := by decide +kernel

private theorem box21897_14_gram5_run : box21897_14_gram3_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_14_gram5_run0 :=
  box21897_14_gram5_run0_eq

def box21897_14_gram5 : Tree 12 := .close 1 0xa031
private theorem box21897_14_gram5_checked : box21897_14_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box21897_14_gram5_run (by decide +kernel)

def box21897_14_gram3 : Tree 12 := .split 11 0x70535371503121303210738521535371321071a4a153 1 10 (144905274355623) box21897_14_gram4 box21897_14_gram5
private theorem box21897_14_gram3_checked : box21897_14_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box21897_14_gram3_run box21897_14_gram3_left_eq box21897_14_gram3_right_eq box21897_14_gram4_checked box21897_14_gram5_checked

private def box21897_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram2_right.bind (run row21897Orientation.signs 32 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a783215386a2857153718271321076a8738571a4a674215386a253718271a75176857385a18565a321536372857153712130321076a8a783215386a28672827121303210))).map Grid.toRows)
private def box21897_14_gram6_run0 : Option (Grid 12) := box21897_14_gram6_run0Rows.map Grid.ofRows
private theorem box21897_14_gram6_run0_eq : (box21897_14_gram2_right.bind (run row21897Orientation.signs 32 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a783215386a2857153718271321076a8738571a4a674215386a253718271a75176857385a18565a321536372857153712130321076a8a783215386a28672827121303210)) = box21897_14_gram6_run0 := by decide +kernel

private def box21897_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram6_run0.bind (run row21897Orientation.signs 32 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a7832153))).map Grid.toRows)
private def box21897_14_gram6_run32 : Option (Grid 12) := box21897_14_gram6_run32Rows.map Grid.ofRows
private theorem box21897_14_gram6_run32_eq : (box21897_14_gram6_run0.bind (run row21897Orientation.signs 32 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a7832153)) = box21897_14_gram6_run32 := by decide +kernel

private def box21897_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram6_run32.bind (run row21897Orientation.signs 15 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051))).map Grid.toRows)
private def box21897_14_gram6_run64 : Option (Grid 12) := box21897_14_gram6_run64Rows.map Grid.ofRows
private theorem box21897_14_gram6_run64_eq : (box21897_14_gram6_run32.bind (run row21897Orientation.signs 15 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051)) = box21897_14_gram6_run64 := by decide +kernel

private theorem box21897_14_gram6_run : box21897_14_gram2_right.bind (run row21897Orientation.signs 79 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a783215386a2857153718271321076a8738571a4a674215386a253718271a75176857385a18565a321536372857153712130321076a8a783215386a28672827121303210) = box21897_14_gram6_run64 :=
  run_from_eq row21897Orientation.signs 32 47 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a783215386a2857153718271321076a8738571a4a674215386a253718271a75176857385a18565a321536372857153712130321076a8a783215386a28672827121303210 box21897_14_gram6_run0_eq (run_from_eq row21897Orientation.signs 32 15 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a7832153 box21897_14_gram6_run32_eq (box21897_14_gram6_run64_eq))

private def box21897_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram6_run64 0 0 1 10 (155207306741143) false).map Grid.toRows)
private def box21897_14_gram6_left : Option (Grid 12) := box21897_14_gram6_leftRows.map Grid.ofRows
private theorem box21897_14_gram6_left_eq : splitChild? row21897Orientation.signs box21897_14_gram6_run64 0 0 1 10 (155207306741143) false = box21897_14_gram6_left := by decide +kernel

private def box21897_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_14_gram6_run64 0 0 1 10 (155207306741143) true).map Grid.toRows)
private def box21897_14_gram6_right : Option (Grid 12) := box21897_14_gram6_rightRows.map Grid.ofRows
private theorem box21897_14_gram6_right_eq : splitChild? row21897Orientation.signs box21897_14_gram6_run64 0 0 1 10 (155207306741143) true = box21897_14_gram6_right := by decide +kernel

private def box21897_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram6_left.bind (run row21897Orientation.signs 32 0x63b9b6a9a9b5b6a5b3a5a674a783a963956376536531613095baa3b963b9a9b3b6a0a960a67463726072b0527642b251b05142a03210b1a570a42153a751a051))).map Grid.toRows)
private def box21897_14_gram7_run0 : Option (Grid 12) := box21897_14_gram7_run0Rows.map Grid.ofRows
private theorem box21897_14_gram7_run0_eq : (box21897_14_gram6_left.bind (run row21897Orientation.signs 32 0x63b9b6a9a9b5b6a5b3a5a674a783a963956376536531613095baa3b963b9a9b3b6a0a960a67463726072b0527642b251b05142a03210b1a570a42153a751a051)) = box21897_14_gram7_run0 := by decide +kernel

private theorem box21897_14_gram7_run : box21897_14_gram6_left.bind (run row21897Orientation.signs 32 0x63b9b6a9a9b5b6a5b3a5a674a783a963956376536531613095baa3b963b9a9b3b6a0a960a67463726072b0527642b251b05142a03210b1a570a42153a751a051) = box21897_14_gram7_run0 :=
  box21897_14_gram7_run0_eq

def box21897_14_gram7 : Tree 12 := .close 32 0x63b9b6a9a9b5b6a5b3a5a674a783a963956376536531613095baa3b963b9a9b3b6a0a960a67463726072b0527642b251b05142a03210b1a570a42153a751a051
private theorem box21897_14_gram7_checked : box21897_14_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box21897_14_gram7_run (by decide +kernel)

private def box21897_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram6_right.bind (run row21897Orientation.signs 32 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b390838053607240b154a1857153714371a751b051a051b0317031b6a0a96085ba76a8a187b3a5b1a571a470a4a674b05498a380a36072b8a154a1a781a351a051a960))).map Grid.toRows)
private def box21897_14_gram8_run0 : Option (Grid 12) := box21897_14_gram8_run0Rows.map Grid.ofRows
private theorem box21897_14_gram8_run0_eq : (box21897_14_gram6_right.bind (run row21897Orientation.signs 32 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b390838053607240b154a1857153714371a751b051a051b0317031b6a0a96085ba76a8a187b3a5b1a571a470a4a674b05498a380a36072b8a154a1a781a351a051a960)) = box21897_14_gram8_run0 := by decide +kernel

private def box21897_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_14_gram8_run0.bind (run row21897Orientation.signs 27 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b39083))).map Grid.toRows)
private def box21897_14_gram8_run32 : Option (Grid 12) := box21897_14_gram8_run32Rows.map Grid.ofRows
private theorem box21897_14_gram8_run32_eq : (box21897_14_gram8_run0.bind (run row21897Orientation.signs 27 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b39083)) = box21897_14_gram8_run32 := by decide +kernel

private theorem box21897_14_gram8_run : box21897_14_gram6_right.bind (run row21897Orientation.signs 59 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b390838053607240b154a1857153714371a751b051a051b0317031b6a0a96085ba76a8a187b3a5b1a571a470a4a674b05498a380a36072b8a154a1a781a351a051a960) = box21897_14_gram8_run32 :=
  run_from_eq row21897Orientation.signs 32 27 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b390838053607240b154a1857153714371a751b051a051b0317031b6a0a96085ba76a8a187b3a5b1a571a470a4a674b05498a380a36072b8a154a1a781a351a051a960 box21897_14_gram8_run0_eq (box21897_14_gram8_run32_eq)

def box21897_14_gram8 : Tree 12 := .close 59 0xa096a9b595b4a67495439043607254a15371a7514351a0515431703194b0b4a09460436095ba63b9a187b3a5738571a470a4a9b390838053607240b154a1857153714371a751b051a051b0317031b6a0a96085ba76a8a187b3a5b1a571a470a4a674b05498a380a36072b8a154a1a781a351a051a960
private theorem box21897_14_gram8_checked : box21897_14_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box21897_14_gram8_run (by decide +kernel)

def box21897_14_gram6 : Tree 12 := .split 79 0xa67476a3b051503163b9b3a57385b64063726072b0525371a751b251b051a051405170315031213032107385a185a674213085715471537176a87385817571a4a674a783215386a254b153718271321076a8b1a57385a185a674a783215386a2857153718271321076a8738571a4a674215386a253718271a75176857385a18565a321536372857153712130321076a8a783215386a28672827121303210 1 10 (155207306741143) box21897_14_gram7 box21897_14_gram8
private theorem box21897_14_gram6_checked : box21897_14_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box21897_14_gram6_run box21897_14_gram6_left_eq box21897_14_gram6_right_eq box21897_14_gram7_checked box21897_14_gram8_checked

def box21897_14_gram2 : Tree 12 := .split 5 0x7640a75170318253a781 3 10 (-63338826695278) box21897_14_gram3 box21897_14_gram6
private theorem box21897_14_gram2_checked : box21897_14_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_14_gram2_run box21897_14_gram2_left_eq box21897_14_gram2_right_eq box21897_14_gram3_checked box21897_14_gram6_checked

def box21897_14_gram0 : Tree 12 := .split 30 0x73852153537121303210738521535371213032107385718521857581857153718271b75180515021213032107385718521858175a1b4827173512130 1 10 (125063208261021) box21897_14_gram1 box21897_14_gram2
private theorem box21897_14_gram0_checked : box21897_14_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_14_start = true :=
  Tree.checkToFrom_split_eq box21897_14_gram0_run box21897_14_gram0_left_eq box21897_14_gram0_right_eq box21897_14_gram1_checked box21897_14_gram2_checked

def box21897_14 : CoherenceTree 12 := .box box21897_14_gram0

theorem box21897_14_checked : box21897_14.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21897_14_gram0)
    box21897_14_start_eq box21897_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
