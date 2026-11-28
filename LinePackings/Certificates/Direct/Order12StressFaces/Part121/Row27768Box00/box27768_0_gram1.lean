module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.Bounds

/-! # Gram checks for row 27768 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_0_gram1_run : box27768_0_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_0_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_0_gram0_left

private def box27768_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram0_left 0 0 1 2 (81041265027343) false).map Grid.toRows)
private def box27768_0_gram1_left : Option (Grid 12) := box27768_0_gram1_leftRows.map Grid.ofRows
private theorem box27768_0_gram1_left_eq : splitChild? row27768Orientation.signs box27768_0_gram0_left 0 0 1 2 (81041265027343) false = box27768_0_gram1_left := by decide +kernel

private def box27768_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram0_left 0 0 1 2 (81041265027343) true).map Grid.toRows)
private def box27768_0_gram1_right : Option (Grid 12) := box27768_0_gram1_rightRows.map Grid.ofRows
private theorem box27768_0_gram1_right_eq : splitChild? row27768Orientation.signs box27768_0_gram0_left 0 0 1 2 (81041265027343) true = box27768_0_gram1_right := by decide +kernel

private def box27768_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram1_left.bind (run row27768Orientation.signs 6 0x73a28271a32182a7a2713210))).map Grid.toRows)
private def box27768_0_gram2_run0 : Option (Grid 12) := box27768_0_gram2_run0Rows.map Grid.ofRows
private theorem box27768_0_gram2_run0_eq : (box27768_0_gram1_left.bind (run row27768Orientation.signs 6 0x73a28271a32182a7a2713210)) = box27768_0_gram2_run0 := by decide +kernel

private theorem box27768_0_gram2_run : box27768_0_gram1_left.bind (run row27768Orientation.signs 6 0x73a28271a32182a7a2713210) = box27768_0_gram2_run0 :=
  box27768_0_gram2_run0_eq

private def box27768_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram2_run0 0 0 0 5 (64902393225976) false).map Grid.toRows)
private def box27768_0_gram2_left : Option (Grid 12) := box27768_0_gram2_leftRows.map Grid.ofRows
private theorem box27768_0_gram2_left_eq : splitChild? row27768Orientation.signs box27768_0_gram2_run0 0 0 0 5 (64902393225976) false = box27768_0_gram2_left := by decide +kernel

private def box27768_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram2_run0 0 0 0 5 (64902393225976) true).map Grid.toRows)
private def box27768_0_gram2_right : Option (Grid 12) := box27768_0_gram2_rightRows.map Grid.ofRows
private theorem box27768_0_gram2_right_eq : splitChild? row27768Orientation.signs box27768_0_gram2_run0 0 0 0 5 (64902393225976) true = box27768_0_gram2_right := by decide +kernel

private def box27768_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram2_left.bind (run row27768Orientation.signs 32 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321532143509250325021509640864095408493a983925390536372a352635260527642983284328032a27143514251732153215021435092503250215095405210))).map Grid.toRows)
private def box27768_0_gram3_run0 : Option (Grid 12) := box27768_0_gram3_run0Rows.map Grid.ofRows
private theorem box27768_0_gram3_run0_eq : (box27768_0_gram2_left.bind (run row27768Orientation.signs 32 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321532143509250325021509640864095408493a983925390536372a352635260527642983284328032a27143514251732153215021435092503250215095405210)) = box27768_0_gram3_run0 := by decide +kernel

private def box27768_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram3_run0.bind (run row27768Orientation.signs 32 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321))).map Grid.toRows)
private def box27768_0_gram3_run32 : Option (Grid 12) := box27768_0_gram3_run32Rows.map Grid.ofRows
private theorem box27768_0_gram3_run32_eq : (box27768_0_gram3_run0.bind (run row27768Orientation.signs 32 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321)) = box27768_0_gram3_run32 := by decide +kernel

private def box27768_0_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram3_run32.bind (run row27768Orientation.signs 3 0x82b682a5b285))).map Grid.toRows)
private def box27768_0_gram3_run64 : Option (Grid 12) := box27768_0_gram3_run64Rows.map Grid.ofRows
private theorem box27768_0_gram3_run64_eq : (box27768_0_gram3_run32.bind (run row27768Orientation.signs 3 0x82b682a5b285)) = box27768_0_gram3_run64 := by decide +kernel

private theorem box27768_0_gram3_run : box27768_0_gram2_left.bind (run row27768Orientation.signs 67 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321532143509250325021509640864095408493a983925390536372a352635260527642983284328032a27143514251732153215021435092503250215095405210) = box27768_0_gram3_run64 :=
  run_from_eq row27768Orientation.signs 32 35 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321532143509250325021509640864095408493a983925390536372a352635260527642983284328032a27143514251732153215021435092503250215095405210 box27768_0_gram3_run0_eq (run_from_eq row27768Orientation.signs 32 3 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321 box27768_0_gram3_run32_eq (box27768_0_gram3_run64_eq))

def box27768_0_gram3 : Tree 12 := .close 67 0x82b682a5b2858593867385a2738263726352763287a1a2717321954086b982b996b898a57364b26471548593a983925390536372a952a35298327632753242314031a3217321532143509250325021509640864095408493a983925390536372a352635260527642983284328032a27143514251732153215021435092503250215095405210
private theorem box27768_0_gram3_checked : box27768_0_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram3_run (by decide +kernel)

private def box27768_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram2_right.bind (run row27768Orientation.signs 3 0x405143509150))).map Grid.toRows)
private def box27768_0_gram4_run0 : Option (Grid 12) := box27768_0_gram4_run0Rows.map Grid.ofRows
private theorem box27768_0_gram4_run0_eq : (box27768_0_gram2_right.bind (run row27768Orientation.signs 3 0x405143509150)) = box27768_0_gram4_run0 := by decide +kernel

private theorem box27768_0_gram4_run : box27768_0_gram2_right.bind (run row27768Orientation.signs 3 0x405143509150) = box27768_0_gram4_run0 :=
  box27768_0_gram4_run0_eq

private def box27768_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram4_run0 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27768_0_gram4_left : Option (Grid 12) := box27768_0_gram4_leftRows.map Grid.ofRows
private theorem box27768_0_gram4_left_eq : splitChild? row27768Orientation.signs box27768_0_gram4_run0 0 0 1 2 (47325571550626) false = box27768_0_gram4_left := by decide +kernel

private def box27768_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram4_run0 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27768_0_gram4_right : Option (Grid 12) := box27768_0_gram4_rightRows.map Grid.ofRows
private theorem box27768_0_gram4_right_eq : splitChild? row27768Orientation.signs box27768_0_gram4_run0 0 0 1 2 (47325571550626) true = box27768_0_gram4_right := by decide +kernel

private def box27768_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram4_left.bind (run row27768Orientation.signs 32 0x86b996b898b698409640864096b860849053867284726072983287a182a17081762153218021849082b6b2648493925386726472a15261527642983282a1a27142518021925032505210))).map Grid.toRows)
private def box27768_0_gram5_run0 : Option (Grid 12) := box27768_0_gram5_run0Rows.map Grid.ofRows
private theorem box27768_0_gram5_run0_eq : (box27768_0_gram4_left.bind (run row27768Orientation.signs 32 0x86b996b898b698409640864096b860849053867284726072983287a182a17081762153218021849082b6b2648493925386726472a15261527642983282a1a27142518021925032505210)) = box27768_0_gram5_run0 := by decide +kernel

private def box27768_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram5_run0.bind (run row27768Orientation.signs 5 0x86b996b898b698409640))).map Grid.toRows)
private def box27768_0_gram5_run32 : Option (Grid 12) := box27768_0_gram5_run32Rows.map Grid.ofRows
private theorem box27768_0_gram5_run32_eq : (box27768_0_gram5_run0.bind (run row27768Orientation.signs 5 0x86b996b898b698409640)) = box27768_0_gram5_run32 := by decide +kernel

private theorem box27768_0_gram5_run : box27768_0_gram4_left.bind (run row27768Orientation.signs 37 0x86b996b898b698409640864096b860849053867284726072983287a182a17081762153218021849082b6b2648493925386726472a15261527642983282a1a27142518021925032505210) = box27768_0_gram5_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x86b996b898b698409640864096b860849053867284726072983287a182a17081762153218021849082b6b2648493925386726472a15261527642983282a1a27142518021925032505210 box27768_0_gram5_run0_eq (box27768_0_gram5_run32_eq)

def box27768_0_gram5 : Tree 12 := .close 37 0x86b996b898b698409640864096b860849053867284726072983287a182a17081762153218021849082b6b2648493925386726472a15261527642983282a1a27142518021925032505210
private theorem box27768_0_gram5_checked : box27768_0_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram5_run (by decide +kernel)

private def box27768_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram4_right.bind (run row27768Orientation.signs 8 0x84939832708163728032923173213210))).map Grid.toRows)
private def box27768_0_gram6_run0 : Option (Grid 12) := box27768_0_gram6_run0Rows.map Grid.ofRows
private theorem box27768_0_gram6_run0_eq : (box27768_0_gram4_right.bind (run row27768Orientation.signs 8 0x84939832708163728032923173213210)) = box27768_0_gram6_run0 := by decide +kernel

private theorem box27768_0_gram6_run : box27768_0_gram4_right.bind (run row27768Orientation.signs 8 0x84939832708163728032923173213210) = box27768_0_gram6_run0 :=
  box27768_0_gram6_run0_eq

private def box27768_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram6_run0 0 0 0 5 (88111547529221) false).map Grid.toRows)
private def box27768_0_gram6_left : Option (Grid 12) := box27768_0_gram6_leftRows.map Grid.ofRows
private theorem box27768_0_gram6_left_eq : splitChild? row27768Orientation.signs box27768_0_gram6_run0 0 0 0 5 (88111547529221) false = box27768_0_gram6_left := by decide +kernel

private def box27768_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram6_run0 0 0 0 5 (88111547529221) true).map Grid.toRows)
private def box27768_0_gram6_right : Option (Grid 12) := box27768_0_gram6_rightRows.map Grid.ofRows
private theorem box27768_0_gram6_right_eq : splitChild? row27768Orientation.signs box27768_0_gram6_run0 0 0 0 5 (88111547529221) true = box27768_0_gram6_right := by decide +kernel

private def box27768_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram6_left.bind (run row27768Orientation.signs 32 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9708491548193905398328432803287a18271849092509150954082b991548193905398329250915095409130b264925390534051423143503250954053105210))).map Grid.toRows)
private def box27768_0_gram7_run0 : Option (Grid 12) := box27768_0_gram7_run0Rows.map Grid.ofRows
private theorem box27768_0_gram7_run0_eq : (box27768_0_gram6_left.bind (run row27768Orientation.signs 32 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9708491548193905398328432803287a18271849092509150954082b991548193905398329250915095409130b264925390534051423143503250954053105210)) = box27768_0_gram7_run0 := by decide +kernel

private def box27768_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram7_run0.bind (run row27768Orientation.signs 32 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9))).map Grid.toRows)
private def box27768_0_gram7_run32 : Option (Grid 12) := box27768_0_gram7_run32Rows.map Grid.ofRows
private theorem box27768_0_gram7_run32_eq : (box27768_0_gram7_run0.bind (run row27768Orientation.signs 32 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9)) = box27768_0_gram7_run32 := by decide +kernel

private def box27768_0_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram7_run32.bind (run row27768Orientation.signs 28 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084))).map Grid.toRows)
private def box27768_0_gram7_run64 : Option (Grid 12) := box27768_0_gram7_run64Rows.map Grid.ofRows
private theorem box27768_0_gram7_run64_eq : (box27768_0_gram7_run32.bind (run row27768Orientation.signs 28 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084)) = box27768_0_gram7_run64 := by decide +kernel

private theorem box27768_0_gram7_run : box27768_0_gram6_left.bind (run row27768Orientation.signs 92 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9708491548193905398328432803287a18271849092509150954082b991548193905398329250915095409130b264925390534051423143503250954053105210) = box27768_0_gram7_run64 :=
  run_from_eq row27768Orientation.signs 32 60 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9708491548193905398328432803287a18271849092509150954082b991548193905398329250915095409130b264925390534051423143503250954053105210 box27768_0_gram7_run0_eq (run_from_eq row27768Orientation.signs 32 28 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9 box27768_0_gram7_run32_eq (box27768_0_gram7_run64_eq))

def box27768_0_gram7 : Tree 12 := .close 92 0x864284328271849032508640524086b982b996b8428798b682b66084819360729832803287a1827184909640864086b982b996b870846084915481939053607298328432803287a1827184909250915096408640954082b97084608481939053607298328432803287a182717021849092509150954082b9708491548193905398328432803287a18271849092509150954082b991548193905398329250915095409130b264925390534051423143503250954053105210
private theorem box27768_0_gram7_checked : box27768_0_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram7_run (by decide +kernel)

private def box27768_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram6_right.bind (run row27768Orientation.signs 4 0x9053405143505310))).map Grid.toRows)
private def box27768_0_gram8_run0 : Option (Grid 12) := box27768_0_gram8_run0Rows.map Grid.ofRows
private theorem box27768_0_gram8_run0_eq : (box27768_0_gram6_right.bind (run row27768Orientation.signs 4 0x9053405143505310)) = box27768_0_gram8_run0 := by decide +kernel

private theorem box27768_0_gram8_run : box27768_0_gram6_right.bind (run row27768Orientation.signs 4 0x9053405143505310) = box27768_0_gram8_run0 :=
  box27768_0_gram8_run0_eq

private def box27768_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram8_run0 0 0 1 2 (64183418288984) false).map Grid.toRows)
private def box27768_0_gram8_left : Option (Grid 12) := box27768_0_gram8_leftRows.map Grid.ofRows
private theorem box27768_0_gram8_left_eq : splitChild? row27768Orientation.signs box27768_0_gram8_run0 0 0 1 2 (64183418288984) false = box27768_0_gram8_left := by decide +kernel

private def box27768_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram8_run0 0 0 1 2 (64183418288984) true).map Grid.toRows)
private def box27768_0_gram8_right : Option (Grid 12) := box27768_0_gram8_rightRows.map Grid.ofRows
private theorem box27768_0_gram8_right_eq : splitChild? row27768Orientation.signs box27768_0_gram8_run0 0 0 1 2 (64183418288984) true = box27768_0_gram8_right := by decide +kernel

private def box27768_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram8_left.bind (run row27768Orientation.signs 32 0x42b6b486b2864286847686a582658593a62176218490954086b996b8618798b686a5859398328432803282a1a62176219640925390536072615260527642a271532170219540521042103210))).map Grid.toRows)
private def box27768_0_gram9_run0 : Option (Grid 12) := box27768_0_gram9_run0Rows.map Grid.ofRows
private theorem box27768_0_gram9_run0_eq : (box27768_0_gram8_left.bind (run row27768Orientation.signs 32 0x42b6b486b2864286847686a582658593a62176218490954086b996b8618798b686a5859398328432803282a1a62176219640925390536072615260527642a271532170219540521042103210)) = box27768_0_gram9_run0 := by decide +kernel

private def box27768_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram9_run0.bind (run row27768Orientation.signs 6 0x42b6b486b2864286847686a5))).map Grid.toRows)
private def box27768_0_gram9_run32 : Option (Grid 12) := box27768_0_gram9_run32Rows.map Grid.ofRows
private theorem box27768_0_gram9_run32_eq : (box27768_0_gram9_run0.bind (run row27768Orientation.signs 6 0x42b6b486b2864286847686a5)) = box27768_0_gram9_run32 := by decide +kernel

private theorem box27768_0_gram9_run : box27768_0_gram8_left.bind (run row27768Orientation.signs 38 0x42b6b486b2864286847686a582658593a62176218490954086b996b8618798b686a5859398328432803282a1a62176219640925390536072615260527642a271532170219540521042103210) = box27768_0_gram9_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x42b6b486b2864286847686a582658593a62176218490954086b996b8618798b686a5859398328432803282a1a62176219640925390536072615260527642a271532170219540521042103210 box27768_0_gram9_run0_eq (box27768_0_gram9_run32_eq)

def box27768_0_gram9 : Tree 12 := .close 38 0x42b6b486b2864286847686a582658593a62176218490954086b996b8618798b686a5859398328432803282a1a62176219640925390536072615260527642a271532170219540521042103210
private theorem box27768_0_gram9_checked : box27768_0_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram9_run (by decide +kernel)

private def box27768_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram8_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686a585939832a621a3219650964092536352615260526342a2714251954052103210))).map Grid.toRows)
private def box27768_0_gram10_run0 : Option (Grid 12) := box27768_0_gram10_run0Rows.map Grid.ofRows
private theorem box27768_0_gram10_run0_eq : (box27768_0_gram8_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686a585939832a621a3219650964092536352615260526342a2714251954052103210)) = box27768_0_gram10_run0 := by decide +kernel

private theorem box27768_0_gram10_run : box27768_0_gram8_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686a585939832a621a3219650964092536352615260526342a2714251954052103210) = box27768_0_gram10_run0 :=
  box27768_0_gram10_run0_eq

def box27768_0_gram10 : Tree 12 := .close 22 0x63b996b8b3a8b39898b686a585939832a621a3219650964092536352615260526342a2714251954052103210
private theorem box27768_0_gram10_checked : box27768_0_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram10_run (by decide +kernel)

def box27768_0_gram8 : Tree 12 := .split 4 0x9053405143505310 1 2 (64183418288984) box27768_0_gram9 box27768_0_gram10
private theorem box27768_0_gram8_checked : box27768_0_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram8_run box27768_0_gram8_left_eq box27768_0_gram8_right_eq box27768_0_gram9_checked box27768_0_gram10_checked

def box27768_0_gram6 : Tree 12 := .split 8 0x84939832708163728032923173213210 0 5 (88111547529221) box27768_0_gram7 box27768_0_gram8
private theorem box27768_0_gram6_checked : box27768_0_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram6_run box27768_0_gram6_left_eq box27768_0_gram6_right_eq box27768_0_gram7_checked box27768_0_gram8_checked

def box27768_0_gram4 : Tree 12 := .split 3 0x405143509150 1 2 (47325571550626) box27768_0_gram5 box27768_0_gram6
private theorem box27768_0_gram4_checked : box27768_0_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram4_run box27768_0_gram4_left_eq box27768_0_gram4_right_eq box27768_0_gram5_checked box27768_0_gram6_checked

def box27768_0_gram2 : Tree 12 := .split 6 0x73a28271a32182a7a2713210 0 5 (64902393225976) box27768_0_gram3 box27768_0_gram4
private theorem box27768_0_gram2_checked : box27768_0_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram2_run box27768_0_gram2_left_eq box27768_0_gram2_right_eq box27768_0_gram3_checked box27768_0_gram4_checked

private def box27768_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram1_right.bind (run row27768Orientation.signs 27 0x21303210827363726072a2714351732153217021213073205210321080327081213032108032a2818271823121303210764221303210))).map Grid.toRows)
private def box27768_0_gram11_run0 : Option (Grid 12) := box27768_0_gram11_run0Rows.map Grid.ofRows
private theorem box27768_0_gram11_run0_eq : (box27768_0_gram1_right.bind (run row27768Orientation.signs 27 0x21303210827363726072a2714351732153217021213073205210321080327081213032108032a2818271823121303210764221303210)) = box27768_0_gram11_run0 := by decide +kernel

private theorem box27768_0_gram11_run : box27768_0_gram1_right.bind (run row27768Orientation.signs 27 0x21303210827363726072a2714351732153217021213073205210321080327081213032108032a2818271823121303210764221303210) = box27768_0_gram11_run0 :=
  box27768_0_gram11_run0_eq

private def box27768_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram11_run0 0 0 0 5 (64902393225976) false).map Grid.toRows)
private def box27768_0_gram11_left : Option (Grid 12) := box27768_0_gram11_leftRows.map Grid.ofRows
private theorem box27768_0_gram11_left_eq : splitChild? row27768Orientation.signs box27768_0_gram11_run0 0 0 0 5 (64902393225976) false = box27768_0_gram11_left := by decide +kernel

private def box27768_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram11_run0 0 0 0 5 (64902393225976) true).map Grid.toRows)
private def box27768_0_gram11_right : Option (Grid 12) := box27768_0_gram11_rightRows.map Grid.ofRows
private theorem box27768_0_gram11_right_eq : splitChild? row27768Orientation.signs box27768_0_gram11_run0 0 0 0 5 (64902393225976) true = box27768_0_gram11_right := by decide +kernel

private def box27768_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram11_left.bind (run row27768Orientation.signs 32 0x86b996b898b698329640864086b996b884768673827392539053637260726042983276328432803287a182714231403173217021849043509640954098307154849380939253905363529832753243514251403153214350925095405210))).map Grid.toRows)
private def box27768_0_gram12_run0 : Option (Grid 12) := box27768_0_gram12_run0Rows.map Grid.ofRows
private theorem box27768_0_gram12_run0_eq : (box27768_0_gram11_left.bind (run row27768Orientation.signs 32 0x86b996b898b698329640864086b996b884768673827392539053637260726042983276328432803287a182714231403173217021849043509640954098307154849380939253905363529832753243514251403153214350925095405210)) = box27768_0_gram12_run0 := by decide +kernel

private def box27768_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram12_run0.bind (run row27768Orientation.signs 15 0x86b996b898b698329640864086b996b88476867382739253905363726072))).map Grid.toRows)
private def box27768_0_gram12_run32 : Option (Grid 12) := box27768_0_gram12_run32Rows.map Grid.ofRows
private theorem box27768_0_gram12_run32_eq : (box27768_0_gram12_run0.bind (run row27768Orientation.signs 15 0x86b996b898b698329640864086b996b88476867382739253905363726072)) = box27768_0_gram12_run32 := by decide +kernel

private theorem box27768_0_gram12_run : box27768_0_gram11_left.bind (run row27768Orientation.signs 47 0x86b996b898b698329640864086b996b884768673827392539053637260726042983276328432803287a182714231403173217021849043509640954098307154849380939253905363529832753243514251403153214350925095405210) = box27768_0_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x86b996b898b698329640864086b996b884768673827392539053637260726042983276328432803287a182714231403173217021849043509640954098307154849380939253905363529832753243514251403153214350925095405210 box27768_0_gram12_run0_eq (box27768_0_gram12_run32_eq)

def box27768_0_gram12 : Tree 12 := .close 47 0x86b996b898b698329640864086b996b884768673827392539053637260726042983276328432803287a182714231403173217021849043509640954098307154849380939253905363529832753243514251403153214350925095405210
private theorem box27768_0_gram12_checked : box27768_0_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram12_run (by decide +kernel)

private def box27768_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram11_right.bind (run row27768Orientation.signs 7 0x9832925360424251405153215210))).map Grid.toRows)
private def box27768_0_gram13_run0 : Option (Grid 12) := box27768_0_gram13_run0Rows.map Grid.ofRows
private theorem box27768_0_gram13_run0_eq : (box27768_0_gram11_right.bind (run row27768Orientation.signs 7 0x9832925360424251405153215210)) = box27768_0_gram13_run0 := by decide +kernel

private theorem box27768_0_gram13_run : box27768_0_gram11_right.bind (run row27768Orientation.signs 7 0x9832925360424251405153215210) = box27768_0_gram13_run0 :=
  box27768_0_gram13_run0_eq

private def box27768_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram13_run0 0 0 0 5 (88111547529221) false).map Grid.toRows)
private def box27768_0_gram13_left : Option (Grid 12) := box27768_0_gram13_leftRows.map Grid.ofRows
private theorem box27768_0_gram13_left_eq : splitChild? row27768Orientation.signs box27768_0_gram13_run0 0 0 0 5 (88111547529221) false = box27768_0_gram13_left := by decide +kernel

private def box27768_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram13_run0 0 0 0 5 (88111547529221) true).map Grid.toRows)
private def box27768_0_gram13_right : Option (Grid 12) := box27768_0_gram13_rightRows.map Grid.ofRows
private theorem box27768_0_gram13_right_eq : splitChild? row27768Orientation.signs box27768_0_gram13_run0 0 0 0 5 (88111547529221) true = box27768_0_gram13_right := by decide +kernel

private def box27768_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram13_left.bind (run row27768Orientation.signs 21 0x96b898b686a585939832a621965096409540618792539053615260527642405142314350954053105210))).map Grid.toRows)
private def box27768_0_gram14_run0 : Option (Grid 12) := box27768_0_gram14_run0Rows.map Grid.ofRows
private theorem box27768_0_gram14_run0_eq : (box27768_0_gram13_left.bind (run row27768Orientation.signs 21 0x96b898b686a585939832a621965096409540618792539053615260527642405142314350954053105210)) = box27768_0_gram14_run0 := by decide +kernel

private theorem box27768_0_gram14_run : box27768_0_gram13_left.bind (run row27768Orientation.signs 21 0x96b898b686a585939832a621965096409540618792539053615260527642405142314350954053105210) = box27768_0_gram14_run0 :=
  box27768_0_gram14_run0_eq

def box27768_0_gram14 : Tree 12 := .close 21 0x96b898b686a585939832a621965096409540618792539053615260527642405142314350954053105210
private theorem box27768_0_gram14_checked : box27768_0_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram14_run (by decide +kernel)

private def box27768_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram13_right.bind (run row27768Orientation.signs 19 0x96b898b68671762198409640618784a5a4758593905361526052753240517621615053105210))).map Grid.toRows)
private def box27768_0_gram15_run0 : Option (Grid 12) := box27768_0_gram15_run0Rows.map Grid.ofRows
private theorem box27768_0_gram15_run0_eq : (box27768_0_gram13_right.bind (run row27768Orientation.signs 19 0x96b898b68671762198409640618784a5a4758593905361526052753240517621615053105210)) = box27768_0_gram15_run0 := by decide +kernel

private theorem box27768_0_gram15_run : box27768_0_gram13_right.bind (run row27768Orientation.signs 19 0x96b898b68671762198409640618784a5a4758593905361526052753240517621615053105210) = box27768_0_gram15_run0 :=
  box27768_0_gram15_run0_eq

def box27768_0_gram15 : Tree 12 := .close 19 0x96b898b68671762198409640618784a5a4758593905361526052753240517621615053105210
private theorem box27768_0_gram15_checked : box27768_0_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram15_run (by decide +kernel)

def box27768_0_gram13 : Tree 12 := .split 7 0x9832925360424251405153215210 0 5 (88111547529221) box27768_0_gram14 box27768_0_gram15
private theorem box27768_0_gram13_checked : box27768_0_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram13_run box27768_0_gram13_left_eq box27768_0_gram13_right_eq box27768_0_gram14_checked box27768_0_gram15_checked

def box27768_0_gram11 : Tree 12 := .split 27 0x21303210827363726072a2714351732153217021213073205210321080327081213032108032a2818271823121303210764221303210 0 5 (64902393225976) box27768_0_gram12 box27768_0_gram13
private theorem box27768_0_gram11_checked : box27768_0_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram11_run box27768_0_gram11_left_eq box27768_0_gram11_right_eq box27768_0_gram12_checked box27768_0_gram13_checked

def box27768_0_gram1 : Tree 12 := .split 0 0x0 1 2 (81041265027343) box27768_0_gram2 box27768_0_gram11
theorem box27768_0_gram1_checked : box27768_0_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram1_run box27768_0_gram1_left_eq box27768_0_gram1_right_eq box27768_0_gram2_checked box27768_0_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
