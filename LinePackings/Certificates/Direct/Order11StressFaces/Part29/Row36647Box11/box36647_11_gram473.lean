module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram472_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_11_gram473_run0 : Option (Grid 11) := box36647_11_gram473_run0Rows.map Grid.ofRows
private theorem box36647_11_gram473_run0_eq : (box36647_11_gram472_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_11_gram473_run0 := by decide +kernel

private theorem box36647_11_gram473_run : box36647_11_gram472_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_11_gram473_run0 :=
  box36647_11_gram473_run0_eq

private def box36647_11_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram473_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram473_left : Option (Grid 11) := box36647_11_gram473_leftRows.map Grid.ofRows
private theorem box36647_11_gram473_left_eq : splitChild? row36647Orientation.signs box36647_11_gram473_run0 0 0 4 5 (62136645636465) false = box36647_11_gram473_left := by decide +kernel

private def box36647_11_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram473_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram473_right : Option (Grid 11) := box36647_11_gram473_rightRows.map Grid.ofRows
private theorem box36647_11_gram473_right_eq : splitChild? row36647Orientation.signs box36647_11_gram473_run0 0 0 4 5 (62136645636465) true = box36647_11_gram473_right := by decide +kernel

private def box36647_11_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram473_left.bind (run row36647Orientation.signs 8 0x6372a0524251502131202154425121a66194915442659564))).map Grid.toRows)
private def box36647_11_gram474_run0 : Option (Grid 11) := box36647_11_gram474_run0Rows.map Grid.ofRows
private theorem box36647_11_gram474_run0_eq : (box36647_11_gram473_left.bind (run row36647Orientation.signs 8 0x6372a0524251502131202154425121a66194915442659564)) = box36647_11_gram474_run0 := by decide +kernel

private def box36647_11_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram474_run0.bind (run row36647Orientation.signs 4 0x6372a05242515021))).map Grid.toRows)
private def box36647_11_gram474_run8 : Option (Grid 11) := box36647_11_gram474_run8Rows.map Grid.ofRows
private theorem box36647_11_gram474_run8_eq : (box36647_11_gram474_run0.bind (run row36647Orientation.signs 4 0x6372a05242515021)) = box36647_11_gram474_run8 := by decide +kernel

private theorem box36647_11_gram474_run : box36647_11_gram473_left.bind (run row36647Orientation.signs 12 0x6372a0524251502131202154425121a66194915442659564) = box36647_11_gram474_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6372a0524251502131202154425121a66194915442659564 box36647_11_gram474_run0_eq (box36647_11_gram474_run8_eq)

private def box36647_11_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram474_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram474_left : Option (Grid 11) := box36647_11_gram474_leftRows.map Grid.ofRows
private theorem box36647_11_gram474_left_eq : splitChild? row36647Orientation.signs box36647_11_gram474_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram474_left := by decide +kernel

private def box36647_11_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram474_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram474_right : Option (Grid 11) := box36647_11_gram474_rightRows.map Grid.ofRows
private theorem box36647_11_gram474_right_eq : splitChild? row36647Orientation.signs box36647_11_gram474_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram474_right := by decide +kernel

private def box36647_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram474_left.bind (run row36647Orientation.signs 4 0x9041869498644051))).map Grid.toRows)
private def box36647_11_gram475_run0 : Option (Grid 11) := box36647_11_gram475_run0Rows.map Grid.ofRows
private theorem box36647_11_gram475_run0_eq : (box36647_11_gram474_left.bind (run row36647Orientation.signs 4 0x9041869498644051)) = box36647_11_gram475_run0 := by decide +kernel

private theorem box36647_11_gram475_run : box36647_11_gram474_left.bind (run row36647Orientation.signs 4 0x9041869498644051) = box36647_11_gram475_run0 :=
  box36647_11_gram475_run0_eq

private def box36647_11_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram475_run0 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram475_left : Option (Grid 11) := box36647_11_gram475_leftRows.map Grid.ofRows
private theorem box36647_11_gram475_left_eq : splitChild? row36647Orientation.signs box36647_11_gram475_run0 0 0 5 6 (112041907122222) false = box36647_11_gram475_left := by decide +kernel

private def box36647_11_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram475_run0 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram475_right : Option (Grid 11) := box36647_11_gram475_rightRows.map Grid.ofRows
private theorem box36647_11_gram475_right_eq : splitChild? row36647Orientation.signs box36647_11_gram475_run0 0 0 5 6 (112041907122222) true = box36647_11_gram475_right := by decide +kernel

private def box36647_11_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram475_left.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a45242a67495a465a2657165956461546152))).map Grid.toRows)
private def box36647_11_gram476_run0 : Option (Grid 11) := box36647_11_gram476_run0Rows.map Grid.ofRows
private theorem box36647_11_gram476_run0_eq : (box36647_11_gram475_left.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a45242a67495a465a2657165956461546152)) = box36647_11_gram476_run0 := by decide +kernel

private def box36647_11_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram476_run0.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a452))).map Grid.toRows)
private def box36647_11_gram476_run8 : Option (Grid 11) := box36647_11_gram476_run8Rows.map Grid.ofRows
private theorem box36647_11_gram476_run8_eq : (box36647_11_gram476_run0.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a452)) = box36647_11_gram476_run8 := by decide +kernel

private def box36647_11_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram476_run8.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a6))).map Grid.toRows)
private def box36647_11_gram476_run16 : Option (Grid 11) := box36647_11_gram476_run16Rows.map Grid.ofRows
private theorem box36647_11_gram476_run16_eq : (box36647_11_gram476_run8.bind (run row36647Orientation.signs 8 0x60525061502185a6865421546052502185a642a686542154a45285a6)) = box36647_11_gram476_run16 := by decide +kernel

private def box36647_11_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram476_run16.bind (run row36647Orientation.signs 6 0x60525061502185a686542154))).map Grid.toRows)
private def box36647_11_gram476_run24 : Option (Grid 11) := box36647_11_gram476_run24Rows.map Grid.ofRows
private theorem box36647_11_gram476_run24_eq : (box36647_11_gram476_run16.bind (run row36647Orientation.signs 6 0x60525061502185a686542154)) = box36647_11_gram476_run24 := by decide +kernel

private theorem box36647_11_gram476_run : box36647_11_gram475_left.bind (run row36647Orientation.signs 30 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a45242a67495a465a2657165956461546152) = box36647_11_gram476_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a45242a67495a465a2657165956461546152 box36647_11_gram476_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a452 box36647_11_gram476_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x60525061502185a6865421546052502185a642a686542154a45285a6 box36647_11_gram476_run16_eq (box36647_11_gram476_run24_eq)))

private def box36647_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram476_run24 0 0 4 5 (55898487950745) false).map Grid.toRows)
private def box36647_11_gram476_left : Option (Grid 11) := box36647_11_gram476_leftRows.map Grid.ofRows
private theorem box36647_11_gram476_left_eq : splitChild? row36647Orientation.signs box36647_11_gram476_run24 0 0 4 5 (55898487950745) false = box36647_11_gram476_left := by decide +kernel

private def box36647_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram476_run24 0 0 4 5 (55898487950745) true).map Grid.toRows)
private def box36647_11_gram476_right : Option (Grid 11) := box36647_11_gram476_rightRows.map Grid.ofRows
private theorem box36647_11_gram476_right_eq : splitChild? row36647Orientation.signs box36647_11_gram476_run24 0 0 4 5 (55898487950745) true = box36647_11_gram476_right := by decide +kernel

private def box36647_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram476_left.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874240518041502182a642a67495a465956482547254815471542154a45242514051))).map Grid.toRows)
private def box36647_11_gram477_run0 : Option (Grid 11) := box36647_11_gram477_run0Rows.map Grid.ofRows
private theorem box36647_11_gram477_run0_eq : (box36647_11_gram476_left.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874240518041502182a642a67495a465956482547254815471542154a45242514051)) = box36647_11_gram477_run0 := by decide +kernel

private def box36647_11_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram477_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874240518041502182a642a67495a4659564))).map Grid.toRows)
private def box36647_11_gram477_run8 : Option (Grid 11) := box36647_11_gram477_run8Rows.map Grid.ofRows
private theorem box36647_11_gram477_run8_eq : (box36647_11_gram477_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874240518041502182a642a67495a4659564)) = box36647_11_gram477_run8 := by decide +kernel

private def box36647_11_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram477_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254705470838742))).map Grid.toRows)
private def box36647_11_gram477_run16 : Option (Grid 11) := box36647_11_gram477_run16Rows.map Grid.ofRows
private theorem box36647_11_gram477_run16_eq : (box36647_11_gram477_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254705470838742)) = box36647_11_gram477_run16 := by decide +kernel

private theorem box36647_11_gram477_run : box36647_11_gram476_left.bind (run row36647Orientation.signs 24 0x6594957474517120725470547083874240518041502182a642a67495a465956482547254815471542154a45242514051) = box36647_11_gram477_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x6594957474517120725470547083874240518041502182a642a67495a465956482547254815471542154a45242514051 box36647_11_gram477_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x6594957474517120725470547083874240518041502182a642a67495a4659564 box36647_11_gram477_run8_eq (box36647_11_gram477_run16_eq))

def box36647_11_gram477 : Tree 11 := .close 24 0x6594957474517120725470547083874240518041502182a642a67495a465956482547254815471542154a45242514051
private theorem box36647_11_gram477_checked : box36647_11_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram476_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram477_run (by decide +kernel)

private def box36647_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram476_right.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a46595648254725491548154715461542154a45242514051))).map Grid.toRows)
private def box36647_11_gram478_run0 : Option (Grid 11) := box36647_11_gram478_run0Rows.map Grid.ofRows
private theorem box36647_11_gram478_run0_eq : (box36647_11_gram476_right.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a46595648254725491548154715461542154a45242514051)) = box36647_11_gram478_run0 := by decide +kernel

private def box36647_11_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run0.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a465956482547254))).map Grid.toRows)
private def box36647_11_gram478_run8 : Option (Grid 11) := box36647_11_gram478_run8Rows.map Grid.ofRows
private theorem box36647_11_gram478_run8_eq : (box36647_11_gram478_run0.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a465956482547254)) = box36647_11_gram478_run8 := by decide +kernel

private def box36647_11_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run8.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041))).map Grid.toRows)
private def box36647_11_gram478_run16 : Option (Grid 11) := box36647_11_gram478_run16Rows.map Grid.ofRows
private theorem box36647_11_gram478_run16_eq : (box36647_11_gram478_run8.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041)) = box36647_11_gram478_run16 := by decide +kernel

private def box36647_11_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run16.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a452))).map Grid.toRows)
private def box36647_11_gram478_run24 : Option (Grid 11) := box36647_11_gram478_run24Rows.map Grid.ofRows
private theorem box36647_11_gram478_run24_eq : (box36647_11_gram478_run16.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a452)) = box36647_11_gram478_run24 := by decide +kernel

private def box36647_11_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run24.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a6))).map Grid.toRows)
private def box36647_11_gram478_run32 : Option (Grid 11) := box36647_11_gram478_run32Rows.map Grid.ofRows
private theorem box36647_11_gram478_run32_eq : (box36647_11_gram478_run24.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a6)) = box36647_11_gram478_run32 := by decide +kernel

private def box36647_11_gram478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run32.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a45287427691))).map Grid.toRows)
private def box36647_11_gram478_run40 : Option (Grid 11) := box36647_11_gram478_run40Rows.map Grid.ofRows
private theorem box36647_11_gram478_run40_eq : (box36647_11_gram478_run32.bind (run row36647Orientation.signs 8 0xa0656594a084508495748054807360724072a45287427691)) = box36647_11_gram478_run40 := by decide +kernel

private def box36647_11_gram478_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram478_run40.bind (run row36647Orientation.signs 4 0xa0656594a0845084))).map Grid.toRows)
private def box36647_11_gram478_run48 : Option (Grid 11) := box36647_11_gram478_run48Rows.map Grid.ofRows
private theorem box36647_11_gram478_run48_eq : (box36647_11_gram478_run40.bind (run row36647Orientation.signs 4 0xa0656594a0845084)) = box36647_11_gram478_run48 := by decide +kernel

private theorem box36647_11_gram478_run : box36647_11_gram476_right.bind (run row36647Orientation.signs 52 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a46595648254725491548154715461542154a45242514051) = box36647_11_gram478_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a46595648254725491548154715461542154a45242514051 box36647_11_gram478_run0_eq (run_from_eq row36647Orientation.signs 8 36 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a465956482547254 box36647_11_gram478_run8_eq (run_from_eq row36647Orientation.signs 8 28 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041 box36647_11_gram478_run16_eq (run_from_eq row36647Orientation.signs 8 20 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a452 box36647_11_gram478_run24_eq (run_from_eq row36647Orientation.signs 8 12 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a6 box36647_11_gram478_run32_eq (run_from_eq row36647Orientation.signs 8 4 0xa0656594a084508495748054807360724072a45287427691 box36647_11_gram478_run40_eq (box36647_11_gram478_run48_eq))))))

def box36647_11_gram478 : Tree 11 := .close 52 0xa0656594a084508495748054807360724072a4528742769170617651745140515021712085a642a672a586a491547154215470547083a4526052a742874276915061765140518041502182a642a67495a46595648254725491548154715461542154a45242514051
private theorem box36647_11_gram478_checked : box36647_11_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram476_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram478_run (by decide +kernel)

def box36647_11_gram476 : Tree 11 := .split 30 0x60525061502185a6865421546052502185a642a686542154a45285a642a68654a45285a642a681a686a4a45242a67495a465a2657165956461546152 4 5 (55898487950745) box36647_11_gram477 box36647_11_gram478
private theorem box36647_11_gram476_checked : box36647_11_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram475_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram476_run box36647_11_gram476_left_eq box36647_11_gram476_right_eq box36647_11_gram477_checked box36647_11_gram478_checked

private def box36647_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram475_right.bind (run row36647Orientation.signs 8 0xa96142a69154a4526052502185a682a642a6a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_11_gram479_run0 : Option (Grid 11) := box36647_11_gram479_run0Rows.map Grid.ofRows
private theorem box36647_11_gram479_run0_eq : (box36647_11_gram475_right.bind (run row36647Orientation.signs 8 0xa96142a69154a4526052502185a682a642a6a465a265a16571652165956461546152)) = box36647_11_gram479_run0 := by decide +kernel

private def box36647_11_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram479_run0.bind (run row36647Orientation.signs 8 0xa96142a69154a4526052502185a682a642a6))).map Grid.toRows)
private def box36647_11_gram479_run8 : Option (Grid 11) := box36647_11_gram479_run8Rows.map Grid.ofRows
private theorem box36647_11_gram479_run8_eq : (box36647_11_gram479_run0.bind (run row36647Orientation.signs 8 0xa96142a69154a4526052502185a682a642a6)) = box36647_11_gram479_run8 := by decide +kernel

private def box36647_11_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram479_run8.bind (run row36647Orientation.signs 1 0xa961))).map Grid.toRows)
private def box36647_11_gram479_run16 : Option (Grid 11) := box36647_11_gram479_run16Rows.map Grid.ofRows
private theorem box36647_11_gram479_run16_eq : (box36647_11_gram479_run8.bind (run row36647Orientation.signs 1 0xa961)) = box36647_11_gram479_run16 := by decide +kernel

private theorem box36647_11_gram479_run : box36647_11_gram475_right.bind (run row36647Orientation.signs 17 0xa96142a69154a4526052502185a682a642a6a465a265a16571652165956461546152) = box36647_11_gram479_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa96142a69154a4526052502185a682a642a6a465a265a16571652165956461546152 box36647_11_gram479_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa96142a69154a4526052502185a682a642a6 box36647_11_gram479_run8_eq (box36647_11_gram479_run16_eq))

private def box36647_11_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram479_run16 0 0 4 5 (55898487950745) false).map Grid.toRows)
private def box36647_11_gram479_left : Option (Grid 11) := box36647_11_gram479_leftRows.map Grid.ofRows
private theorem box36647_11_gram479_left_eq : splitChild? row36647Orientation.signs box36647_11_gram479_run16 0 0 4 5 (55898487950745) false = box36647_11_gram479_left := by decide +kernel

private def box36647_11_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram479_run16 0 0 4 5 (55898487950745) true).map Grid.toRows)
private def box36647_11_gram479_right : Option (Grid 11) := box36647_11_gram479_rightRows.map Grid.ofRows
private theorem box36647_11_gram479_right_eq : splitChild? row36647Orientation.signs box36647_11_gram479_run16 0 0 4 5 (55898487950745) true = box36647_11_gram479_right := by decide +kernel

private def box36647_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram479_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165956498548254915461542154a4524251))).map Grid.toRows)
private def box36647_11_gram480_run0 : Option (Grid 11) := box36647_11_gram480_run0Rows.map Grid.ofRows
private theorem box36647_11_gram480_run0_eq : (box36647_11_gram479_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165956498548254915461542154a4524251)) = box36647_11_gram480_run0 := by decide +kernel

private def box36647_11_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165))).map Grid.toRows)
private def box36647_11_gram480_run8 : Option (Grid 11) := box36647_11_gram480_run8Rows.map Grid.ofRows
private theorem box36647_11_gram480_run8_eq : (box36647_11_gram480_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165)) = box36647_11_gram480_run8 := by decide +kernel

private def box36647_11_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a061))).map Grid.toRows)
private def box36647_11_gram480_run16 : Option (Grid 11) := box36647_11_gram480_run16Rows.map Grid.ofRows
private theorem box36647_11_gram480_run16_eq : (box36647_11_gram480_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a061)) = box36647_11_gram480_run16 := by decide +kernel

private def box36647_11_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654))).map Grid.toRows)
private def box36647_11_gram480_run24 : Option (Grid 11) := box36647_11_gram480_run24Rows.map Grid.ofRows
private theorem box36647_11_gram480_run24_eq : (box36647_11_gram480_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654)) = box36647_11_gram480_run24 := by decide +kernel

private def box36647_11_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a961706150614051))).map Grid.toRows)
private def box36647_11_gram480_run32 : Option (Grid 11) := box36647_11_gram480_run32Rows.map Grid.ofRows
private theorem box36647_11_gram480_run32_eq : (box36647_11_gram480_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a961706150614051)) = box36647_11_gram480_run32 := by decide +kernel

private def box36647_11_gram480_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083))).map Grid.toRows)
private def box36647_11_gram480_run40 : Option (Grid 11) := box36647_11_gram480_run40Rows.map Grid.ofRows
private theorem box36647_11_gram480_run40_eq : (box36647_11_gram480_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083)) = box36647_11_gram480_run40 := by decide +kernel

private def box36647_11_gram480_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730))).map Grid.toRows)
private def box36647_11_gram480_run48 : Option (Grid 11) := box36647_11_gram480_run48Rows.map Grid.ofRows
private theorem box36647_11_gram480_run48_eq : (box36647_11_gram480_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730)) = box36647_11_gram480_run48 := by decide +kernel

private def box36647_11_gram480_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run48.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a0849854))).map Grid.toRows)
private def box36647_11_gram480_run56 : Option (Grid 11) := box36647_11_gram480_run56Rows.map Grid.ofRows
private theorem box36647_11_gram480_run56_eq : (box36647_11_gram480_run48.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a0849854)) = box36647_11_gram480_run56 := by decide +kernel

private def box36647_11_gram480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run56.bind (run row36647Orientation.signs 8 0x7043748243827082437280724072874287324051827032708730))).map Grid.toRows)
private def box36647_11_gram480_run64 : Option (Grid 11) := box36647_11_gram480_run64Rows.map Grid.ofRows
private theorem box36647_11_gram480_run64_eq : (box36647_11_gram480_run56.bind (run row36647Orientation.signs 8 0x7043748243827082437280724072874287324051827032708730)) = box36647_11_gram480_run64 := by decide +kernel

private def box36647_11_gram480_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram480_run64.bind (run row36647Orientation.signs 5 0x70437482438270824372))).map Grid.toRows)
private def box36647_11_gram480_run72 : Option (Grid 11) := box36647_11_gram480_run72Rows.map Grid.ofRows
private theorem box36647_11_gram480_run72_eq : (box36647_11_gram480_run64.bind (run row36647Orientation.signs 5 0x70437482438270824372)) = box36647_11_gram480_run72 := by decide +kernel

private theorem box36647_11_gram480_run : box36647_11_gram479_left.bind (run row36647Orientation.signs 77 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165956498548254915461542154a4524251) = box36647_11_gram480_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165956498548254915461542154a4524251 box36647_11_gram480_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165 box36647_11_gram480_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a061 box36647_11_gram480_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654 box36647_11_gram480_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a961706150614051 box36647_11_gram480_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083 box36647_11_gram480_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730 box36647_11_gram480_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a0849854 box36647_11_gram480_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x7043748243827082437280724072874287324051827032708730 box36647_11_gram480_run64_eq (box36647_11_gram480_run72_eq)))))))))

def box36647_11_gram480 : Tree 11 := .close 77 0x704374824382708243728072407287428732405182703270873082a980a9a098509742a69276a084985472547083907270617451405180418730712085a981a990a872a5985487547083605290a1a7917691a9617061506140518041a021502185a981a9985487547654915471542154a45260528742a961a06150614051502185a942a67495a465a165956498548254915461542154a4524251
private theorem box36647_11_gram480_checked : box36647_11_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram479_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram480_run (by decide +kernel)

private def box36647_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram479_right.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154a961a36142a6a165956463546154a452))).map Grid.toRows)
private def box36647_11_gram481_run0 : Option (Grid 11) := box36647_11_gram481_run0Rows.map Grid.ofRows
private theorem box36647_11_gram481_run0_eq : (box36647_11_gram479_right.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154a961a36142a6a165956463546154a452)) = box36647_11_gram481_run0 := by decide +kernel

private def box36647_11_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram481_run0.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154))).map Grid.toRows)
private def box36647_11_gram481_run8 : Option (Grid 11) := box36647_11_gram481_run8Rows.map Grid.ofRows
private theorem box36647_11_gram481_run8_eq : (box36647_11_gram481_run0.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154)) = box36647_11_gram481_run8 := by decide +kernel

private def box36647_11_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram481_run8.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a961))).map Grid.toRows)
private def box36647_11_gram481_run16 : Option (Grid 11) := box36647_11_gram481_run16Rows.map Grid.ofRows
private theorem box36647_11_gram481_run16_eq : (box36647_11_gram481_run8.bind (run row36647Orientation.signs 8 0x543043a840a853974085a3424081804185a981a993a843a89854a342a961)) = box36647_11_gram481_run16 := by decide +kernel

private def box36647_11_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram481_run16.bind (run row36647Orientation.signs 7 0x543043a840a853974085a3424081))).map Grid.toRows)
private def box36647_11_gram481_run24 : Option (Grid 11) := box36647_11_gram481_run24Rows.map Grid.ofRows
private theorem box36647_11_gram481_run24_eq : (box36647_11_gram481_run16.bind (run row36647Orientation.signs 7 0x543043a840a853974085a3424081)) = box36647_11_gram481_run24 := by decide +kernel

private theorem box36647_11_gram481_run : box36647_11_gram479_right.bind (run row36647Orientation.signs 31 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154a961a36142a6a165956463546154a452) = box36647_11_gram481_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154a961a36142a6a165956463546154a452 box36647_11_gram481_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154 box36647_11_gram481_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x543043a840a853974085a3424081804185a981a993a843a89854a342a961 box36647_11_gram481_run16_eq (box36647_11_gram481_run24_eq)))

def box36647_11_gram481 : Tree 11 := .close 31 0x543043a840a853974085a3424081804185a981a993a843a89854a342a9614051a021502185a943a8985491542154a961a36142a6a165956463546154a452
private theorem box36647_11_gram481_checked : box36647_11_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram479_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram481_run (by decide +kernel)

def box36647_11_gram479 : Tree 11 := .split 17 0xa96142a69154a4526052502185a682a642a6a465a265a16571652165956461546152 4 5 (55898487950745) box36647_11_gram480 box36647_11_gram481
private theorem box36647_11_gram479_checked : box36647_11_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram475_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram479_run box36647_11_gram479_left_eq box36647_11_gram479_right_eq box36647_11_gram480_checked box36647_11_gram481_checked

def box36647_11_gram475 : Tree 11 := .split 4 0x9041869498644051 5 6 (112041907122222) box36647_11_gram476 box36647_11_gram479
private theorem box36647_11_gram475_checked : box36647_11_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram474_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram475_run box36647_11_gram475_left_eq box36647_11_gram475_right_eq box36647_11_gram476_checked box36647_11_gram479_checked

private def box36647_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram474_right.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a265a452654242a6a465a452))).map Grid.toRows)
private def box36647_11_gram482_run0 : Option (Grid 11) := box36647_11_gram482_run0Rows.map Grid.ofRows
private theorem box36647_11_gram482_run0_eq : (box36647_11_gram474_right.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a265a452654242a6a465a452)) = box36647_11_gram482_run0 := by decide +kernel

private def box36647_11_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram482_run0.bind (run row36647Orientation.signs 5 0x65416154645261526542))).map Grid.toRows)
private def box36647_11_gram482_run8 : Option (Grid 11) := box36647_11_gram482_run8Rows.map Grid.ofRows
private theorem box36647_11_gram482_run8_eq : (box36647_11_gram482_run0.bind (run row36647Orientation.signs 5 0x65416154645261526542)) = box36647_11_gram482_run8 := by decide +kernel

private theorem box36647_11_gram482_run : box36647_11_gram474_right.bind (run row36647Orientation.signs 13 0x6541615464526152654242a6a465a265a452654242a6a465a452) = box36647_11_gram482_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6541615464526152654242a6a465a265a452654242a6a465a452 box36647_11_gram482_run0_eq (box36647_11_gram482_run8_eq)

def box36647_11_gram482 : Tree 11 := .close 13 0x6541615464526152654242a6a465a265a452654242a6a465a452
private theorem box36647_11_gram482_checked : box36647_11_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram474_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram482_run (by decide +kernel)

def box36647_11_gram474 : Tree 11 := .split 12 0x6372a0524251502131202154425121a66194915442659564 4 6 (-186899799350857) box36647_11_gram475 box36647_11_gram482
private theorem box36647_11_gram474_checked : box36647_11_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram473_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram474_run box36647_11_gram474_left_eq box36647_11_gram474_right_eq box36647_11_gram475_checked box36647_11_gram482_checked

private def box36647_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram473_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_11_gram483_run0 : Option (Grid 11) := box36647_11_gram483_run0Rows.map Grid.ofRows
private theorem box36647_11_gram483_run0_eq : (box36647_11_gram473_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_11_gram483_run0 := by decide +kernel

private theorem box36647_11_gram483_run : box36647_11_gram473_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_11_gram483_run0 :=
  box36647_11_gram483_run0_eq

private def box36647_11_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram483_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram483_left : Option (Grid 11) := box36647_11_gram483_leftRows.map Grid.ofRows
private theorem box36647_11_gram483_left_eq : splitChild? row36647Orientation.signs box36647_11_gram483_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram483_left := by decide +kernel

private def box36647_11_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram483_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram483_right : Option (Grid 11) := box36647_11_gram483_rightRows.map Grid.ofRows
private theorem box36647_11_gram483_right_eq : splitChild? row36647Orientation.signs box36647_11_gram483_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram483_right := by decide +kernel

private def box36647_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram483_left.bind (run row36647Orientation.signs 8 0x31206372a0525021215442a621a6a46561949154a49698649564))).map Grid.toRows)
private def box36647_11_gram484_run0 : Option (Grid 11) := box36647_11_gram484_run0Rows.map Grid.ofRows
private theorem box36647_11_gram484_run0_eq : (box36647_11_gram483_left.bind (run row36647Orientation.signs 8 0x31206372a0525021215442a621a6a46561949154a49698649564)) = box36647_11_gram484_run0 := by decide +kernel

private def box36647_11_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram484_run0.bind (run row36647Orientation.signs 5 0x31206372a05250212154))).map Grid.toRows)
private def box36647_11_gram484_run8 : Option (Grid 11) := box36647_11_gram484_run8Rows.map Grid.ofRows
private theorem box36647_11_gram484_run8_eq : (box36647_11_gram484_run0.bind (run row36647Orientation.signs 5 0x31206372a05250212154)) = box36647_11_gram484_run8 := by decide +kernel

private theorem box36647_11_gram484_run : box36647_11_gram483_left.bind (run row36647Orientation.signs 13 0x31206372a0525021215442a621a6a46561949154a49698649564) = box36647_11_gram484_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x31206372a0525021215442a621a6a46561949154a49698649564 box36647_11_gram484_run0_eq (box36647_11_gram484_run8_eq)

private def box36647_11_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram484_run8 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram484_left : Option (Grid 11) := box36647_11_gram484_leftRows.map Grid.ofRows
private theorem box36647_11_gram484_left_eq : splitChild? row36647Orientation.signs box36647_11_gram484_run8 0 0 5 6 (112041907122222) false = box36647_11_gram484_left := by decide +kernel

private def box36647_11_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram484_run8 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram484_right : Option (Grid 11) := box36647_11_gram484_rightRows.map Grid.ofRows
private theorem box36647_11_gram484_right_eq : splitChild? row36647Orientation.signs box36647_11_gram484_run8 0 0 5 6 (112041907122222) true = box36647_11_gram484_right := by decide +kernel

private def box36647_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram484_left.bind (run row36647Orientation.signs 8 0xa961765185a642a6a465a2657165956461546152))).map Grid.toRows)
private def box36647_11_gram485_run0 : Option (Grid 11) := box36647_11_gram485_run0Rows.map Grid.ofRows
private theorem box36647_11_gram485_run0_eq : (box36647_11_gram484_left.bind (run row36647Orientation.signs 8 0xa961765185a642a6a465a2657165956461546152)) = box36647_11_gram485_run0 := by decide +kernel

private def box36647_11_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram485_run0.bind (run row36647Orientation.signs 2 0xa9617651))).map Grid.toRows)
private def box36647_11_gram485_run8 : Option (Grid 11) := box36647_11_gram485_run8Rows.map Grid.ofRows
private theorem box36647_11_gram485_run8_eq : (box36647_11_gram485_run0.bind (run row36647Orientation.signs 2 0xa9617651)) = box36647_11_gram485_run8 := by decide +kernel

private theorem box36647_11_gram485_run : box36647_11_gram484_left.bind (run row36647Orientation.signs 10 0xa961765185a642a6a465a2657165956461546152) = box36647_11_gram485_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa961765185a642a6a465a2657165956461546152 box36647_11_gram485_run0_eq (box36647_11_gram485_run8_eq)

private def box36647_11_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram485_run8 0 0 4 5 (68374803322184) false).map Grid.toRows)
private def box36647_11_gram485_left : Option (Grid 11) := box36647_11_gram485_leftRows.map Grid.ofRows
private theorem box36647_11_gram485_left_eq : splitChild? row36647Orientation.signs box36647_11_gram485_run8 0 0 4 5 (68374803322184) false = box36647_11_gram485_left := by decide +kernel

private def box36647_11_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram485_run8 0 0 4 5 (68374803322184) true).map Grid.toRows)
private def box36647_11_gram485_right : Option (Grid 11) := box36647_11_gram485_rightRows.map Grid.ofRows
private theorem box36647_11_gram485_right_eq : splitChild? row36647Orientation.signs box36647_11_gram485_run8 0 0 4 5 (68374803322184) true = box36647_11_gram485_right := by decide +kernel

private def box36647_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram485_left.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a16586a495648254915461542154a4524251))).map Grid.toRows)
private def box36647_11_gram486_run0 : Option (Grid 11) := box36647_11_gram486_run0Rows.map Grid.ofRows
private theorem box36647_11_gram486_run0_eq : (box36647_11_gram485_left.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a16586a495648254915461542154a4524251)) = box36647_11_gram486_run0 := by decide +kernel

private def box36647_11_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram486_run0.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a165))).map Grid.toRows)
private def box36647_11_gram486_run8 : Option (Grid 11) := box36647_11_gram486_run8Rows.map Grid.ofRows
private theorem box36647_11_gram486_run8_eq : (box36647_11_gram486_run0.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a165)) = box36647_11_gram486_run8 := by decide +kernel

private def box36647_11_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram486_run8.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051))).map Grid.toRows)
private def box36647_11_gram486_run16 : Option (Grid 11) := box36647_11_gram486_run16Rows.map Grid.ofRows
private theorem box36647_11_gram486_run16_eq : (box36647_11_gram486_run8.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051)) = box36647_11_gram486_run16 := by decide +kernel

private def box36647_11_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram486_run16.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154))).map Grid.toRows)
private def box36647_11_gram486_run24 : Option (Grid 11) := box36647_11_gram486_run24Rows.map Grid.ofRows
private theorem box36647_11_gram486_run24_eq : (box36647_11_gram486_run16.bind (run row36647Orientation.signs 8 0x40a84075708380738742706140518041a021502181a972a598549154)) = box36647_11_gram486_run24 := by decide +kernel

private def box36647_11_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram486_run24.bind (run row36647Orientation.signs 6 0x40a840757083807387427061))).map Grid.toRows)
private def box36647_11_gram486_run32 : Option (Grid 11) := box36647_11_gram486_run32Rows.map Grid.ofRows
private theorem box36647_11_gram486_run32_eq : (box36647_11_gram486_run24.bind (run row36647Orientation.signs 6 0x40a840757083807387427061)) = box36647_11_gram486_run32 := by decide +kernel

private theorem box36647_11_gram486_run : box36647_11_gram485_left.bind (run row36647Orientation.signs 38 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a16586a495648254915461542154a4524251) = box36647_11_gram486_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a16586a495648254915461542154a4524251 box36647_11_gram486_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a165 box36647_11_gram486_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051 box36647_11_gram486_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84075708380738742706140518041a021502181a972a598549154 box36647_11_gram486_run24_eq (box36647_11_gram486_run32_eq))))

def box36647_11_gram486 : Tree 11 := .close 38 0x40a84075708380738742706140518041a021502181a972a598549154715421546052a7427691a961a0614051502185a682a642a674957195a465a16586a495648254915461542154a4524251
private theorem box36647_11_gram486_checked : box36647_11_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram485_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram486_run (by decide +kernel)

private def box36647_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram485_right.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465a16595648254915461542154a4524251))).map Grid.toRows)
private def box36647_11_gram487_run0 : Option (Grid 11) := box36647_11_gram487_run0Rows.map Grid.ofRows
private theorem box36647_11_gram487_run0_eq : (box36647_11_gram485_right.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465a16595648254915461542154a4524251)) = box36647_11_gram487_run0 := by decide +kernel

private def box36647_11_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram487_run0.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465))).map Grid.toRows)
private def box36647_11_gram487_run8 : Option (Grid 11) := box36647_11_gram487_run8Rows.map Grid.ofRows
private theorem box36647_11_gram487_run8_eq : (box36647_11_gram487_run0.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465)) = box36647_11_gram487_run8 := by decide +kernel

private def box36647_11_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram487_run8.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051))).map Grid.toRows)
private def box36647_11_gram487_run16 : Option (Grid 11) := box36647_11_gram487_run16Rows.map Grid.ofRows
private theorem box36647_11_gram487_run16_eq : (box36647_11_gram487_run8.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051)) = box36647_11_gram487_run16 := by decide +kernel

private def box36647_11_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram487_run16.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a598549154))).map Grid.toRows)
private def box36647_11_gram487_run24 : Option (Grid 11) := box36647_11_gram487_run24Rows.map Grid.ofRows
private theorem box36647_11_gram487_run24_eq : (box36647_11_gram487_run16.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a598549154)) = box36647_11_gram487_run24 := by decide +kernel

private def box36647_11_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram487_run24.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a084708380737492874270614051))).map Grid.toRows)
private def box36647_11_gram487_run32 : Option (Grid 11) := box36647_11_gram487_run32Rows.map Grid.ofRows
private theorem box36647_11_gram487_run32_eq : (box36647_11_gram487_run24.bind (run row36647Orientation.signs 8 0x8742873282703240873040a8a084708380737492874270614051)) = box36647_11_gram487_run32 := by decide +kernel

private def box36647_11_gram487_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram487_run32.bind (run row36647Orientation.signs 5 0x87428732827032408730))).map Grid.toRows)
private def box36647_11_gram487_run40 : Option (Grid 11) := box36647_11_gram487_run40Rows.map Grid.ofRows
private theorem box36647_11_gram487_run40_eq : (box36647_11_gram487_run32.bind (run row36647Orientation.signs 5 0x87428732827032408730)) = box36647_11_gram487_run40 := by decide +kernel

private theorem box36647_11_gram487_run : box36647_11_gram485_right.bind (run row36647Orientation.signs 45 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465a16595648254915461542154a4524251) = box36647_11_gram487_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465a16595648254915461542154a4524251 box36647_11_gram487_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465 box36647_11_gram487_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051 box36647_11_gram487_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a598549154 box36647_11_gram487_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x8742873282703240873040a8a084708380737492874270614051 box36647_11_gram487_run32_eq (box36647_11_gram487_run40_eq)))))

def box36647_11_gram487 : Tree 11 := .close 45 0x8742873282703240873040a8a0847083807374928742706140518041a02182a981a982a672a5985491547154215460525042a7917691a9614051502185a943a842a674957195a4657465a16595648254915461542154a4524251
private theorem box36647_11_gram487_checked : box36647_11_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram485_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram487_run (by decide +kernel)

def box36647_11_gram485 : Tree 11 := .split 10 0xa961765185a642a6a465a2657165956461546152 4 5 (68374803322184) box36647_11_gram486 box36647_11_gram487
private theorem box36647_11_gram485_checked : box36647_11_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram484_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram485_run box36647_11_gram485_left_eq box36647_11_gram485_right_eq box36647_11_gram486_checked box36647_11_gram487_checked

private def box36647_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram484_right.bind (run row36647Orientation.signs 8 0x85a9a961a165615461529154215485a682a642a67465a2659564))).map Grid.toRows)
private def box36647_11_gram488_run0 : Option (Grid 11) := box36647_11_gram488_run0Rows.map Grid.ofRows
private theorem box36647_11_gram488_run0_eq : (box36647_11_gram484_right.bind (run row36647Orientation.signs 8 0x85a9a961a165615461529154215485a682a642a67465a2659564)) = box36647_11_gram488_run0 := by decide +kernel

private def box36647_11_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram488_run0.bind (run row36647Orientation.signs 5 0x85a9a961a16561546152))).map Grid.toRows)
private def box36647_11_gram488_run8 : Option (Grid 11) := box36647_11_gram488_run8Rows.map Grid.ofRows
private theorem box36647_11_gram488_run8_eq : (box36647_11_gram488_run0.bind (run row36647Orientation.signs 5 0x85a9a961a16561546152)) = box36647_11_gram488_run8 := by decide +kernel

private theorem box36647_11_gram488_run : box36647_11_gram484_right.bind (run row36647Orientation.signs 13 0x85a9a961a165615461529154215485a682a642a67465a2659564) = box36647_11_gram488_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a9a961a165615461529154215485a682a642a67465a2659564 box36647_11_gram488_run0_eq (box36647_11_gram488_run8_eq)

private def box36647_11_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram488_run8 0 0 4 5 (68374803322184) false).map Grid.toRows)
private def box36647_11_gram488_left : Option (Grid 11) := box36647_11_gram488_leftRows.map Grid.ofRows
private theorem box36647_11_gram488_left_eq : splitChild? row36647Orientation.signs box36647_11_gram488_run8 0 0 4 5 (68374803322184) false = box36647_11_gram488_left := by decide +kernel

private def box36647_11_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram488_run8 0 0 4 5 (68374803322184) true).map Grid.toRows)
private def box36647_11_gram488_right : Option (Grid 11) := box36647_11_gram488_rightRows.map Grid.ofRows
private theorem box36647_11_gram488_right_eq : splitChild? row36647Orientation.signs box36647_11_gram488_run8 0 0 4 5 (68374803322184) true = box36647_11_gram488_right := by decide +kernel

private def box36647_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram488_left.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465a1659564985463549154615442514051))).map Grid.toRows)
private def box36647_11_gram489_run0 : Option (Grid 11) := box36647_11_gram489_run0Rows.map Grid.ofRows
private theorem box36647_11_gram489_run0_eq : (box36647_11_gram488_left.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465a1659564985463549154615442514051)) = box36647_11_gram489_run0 := by decide +kernel

private def box36647_11_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram489_run0.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465))).map Grid.toRows)
private def box36647_11_gram489_run8 : Option (Grid 11) := box36647_11_gram489_run8Rows.map Grid.ofRows
private theorem box36647_11_gram489_run8_eq : (box36647_11_gram489_run0.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465)) = box36647_11_gram489_run8 := by decide +kernel

private def box36647_11_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram489_run8.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a8985491547154))).map Grid.toRows)
private def box36647_11_gram489_run16 : Option (Grid 11) := box36647_11_gram489_run16Rows.map Grid.ofRows
private theorem box36647_11_gram489_run16_eq : (box36647_11_gram489_run8.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a8985491547154)) = box36647_11_gram489_run16 := by decide +kernel

private def box36647_11_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram489_run16.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a9614051))).map Grid.toRows)
private def box36647_11_gram489_run24 : Option (Grid 11) := box36647_11_gram489_run24Rows.map Grid.ofRows
private theorem box36647_11_gram489_run24_eq : (box36647_11_gram489_run16.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a9614051)) = box36647_11_gram489_run24 := by decide +kernel

private def box36647_11_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram489_run24.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5))).map Grid.toRows)
private def box36647_11_gram489_run32 : Option (Grid 11) := box36647_11_gram489_run32Rows.map Grid.ofRows
private theorem box36647_11_gram489_run32_eq : (box36647_11_gram489_run24.bind (run row36647Orientation.signs 8 0x312032103297319772a5a76576947154749293727432324093a843a872a5)) = box36647_11_gram489_run32 := by decide +kernel

private def box36647_11_gram489_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram489_run32.bind (run row36647Orientation.signs 7 0x312032103297319772a5a7657694))).map Grid.toRows)
private def box36647_11_gram489_run40 : Option (Grid 11) := box36647_11_gram489_run40Rows.map Grid.ofRows
private theorem box36647_11_gram489_run40_eq : (box36647_11_gram489_run32.bind (run row36647Orientation.signs 7 0x312032103297319772a5a7657694)) = box36647_11_gram489_run40 := by decide +kernel

private theorem box36647_11_gram489_run : box36647_11_gram488_left.bind (run row36647Orientation.signs 47 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465a1659564985463549154615442514051) = box36647_11_gram489_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465a1659564985463549154615442514051 box36647_11_gram489_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465 box36647_11_gram489_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a8985491547154 box36647_11_gram489_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a9614051 box36647_11_gram489_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x312032103297319772a5a76576947154749293727432324093a843a872a5 box36647_11_gram489_run32_eq (box36647_11_gram489_run40_eq)))))

def box36647_11_gram489 : Tree 11 := .close 47 0x312032103297319772a5a76576947154749293727432324093a843a872a5408598548054a342a7914081a96140518041502185a981a943a89854915471542154a452a961a36185a942a67495a465a1659564985463549154615442514051
private theorem box36647_11_gram489_checked : box36647_11_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram488_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram489_run (by decide +kernel)

private def box36647_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram488_right.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a16521659564985463548254915461544251))).map Grid.toRows)
private def box36647_11_gram490_run0 : Option (Grid 11) := box36647_11_gram490_run0Rows.map Grid.ofRows
private theorem box36647_11_gram490_run0_eq : (box36647_11_gram488_right.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a16521659564985463548254915461544251)) = box36647_11_gram490_run0 := by decide +kernel

private def box36647_11_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run0.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a165))).map Grid.toRows)
private def box36647_11_gram490_run8 : Option (Grid 11) := box36647_11_gram490_run8Rows.map Grid.ofRows
private theorem box36647_11_gram490_run8_eq : (box36647_11_gram490_run0.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a165)) = box36647_11_gram490_run8 := by decide +kernel

private def box36647_11_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run8.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154))).map Grid.toRows)
private def box36647_11_gram490_run16 : Option (Grid 11) := box36647_11_gram490_run16Rows.map Grid.ofRows
private theorem box36647_11_gram490_run16_eq : (box36647_11_gram490_run8.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154)) = box36647_11_gram490_run16 := by decide +kernel

private def box36647_11_gram490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run16.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342))).map Grid.toRows)
private def box36647_11_gram490_run24 : Option (Grid 11) := box36647_11_gram490_run24Rows.map Grid.ofRows
private theorem box36647_11_gram490_run24_eq : (box36647_11_gram490_run16.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342)) = box36647_11_gram490_run24 := by decide +kernel

private def box36647_11_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run24.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a342804131203210))).map Grid.toRows)
private def box36647_11_gram490_run32 : Option (Grid 11) := box36647_11_gram490_run32Rows.map Grid.ofRows
private theorem box36647_11_gram490_run32_eq : (box36647_11_gram490_run24.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a8539731848154a0839372a342804131203210)) = box36647_11_gram490_run32 := by decide +kernel

private def box36647_11_gram490_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run32.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a85397))).map Grid.toRows)
private def box36647_11_gram490_run40 : Option (Grid 11) := box36647_11_gram490_run40Rows.map Grid.ofRows
private theorem box36647_11_gram490_run40_eq : (box36647_11_gram490_run32.bind (run row36647Orientation.signs 8 0x4083805340535062534260a1321043a85397)) = box36647_11_gram490_run40 := by decide +kernel

private def box36647_11_gram490_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram490_run40.bind (run row36647Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36647_11_gram490_run48 : Option (Grid 11) := box36647_11_gram490_run48Rows.map Grid.ofRows
private theorem box36647_11_gram490_run48_eq : (box36647_11_gram490_run40.bind (run row36647Orientation.signs 1 0x4083)) = box36647_11_gram490_run48 := by decide +kernel

private theorem box36647_11_gram490_run : box36647_11_gram488_right.bind (run row36647Orientation.signs 49 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a16521659564985463548254915461544251) = box36647_11_gram490_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a16521659564985463548254915461544251 box36647_11_gram490_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a165 box36647_11_gram490_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154 box36647_11_gram490_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342 box36647_11_gram490_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x4083805340535062534260a1321043a8539731848154a0839372a342804131203210 box36647_11_gram490_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x4083805340535062534260a1321043a85397 box36647_11_gram490_run40_eq (box36647_11_gram490_run48_eq))))))

def box36647_11_gram490 : Tree 11 := .close 49 0x4083805340535062534260a1321043a8539731848154a0839372a34280413120321085a993a843a83184985481544382a342a961405185a982a981a943a898549154a452a961a361502185a9a4654265a16521659564985463548254915461544251
private theorem box36647_11_gram490_checked : box36647_11_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram488_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram490_run (by decide +kernel)

def box36647_11_gram488 : Tree 11 := .split 13 0x85a9a961a165615461529154215485a682a642a67465a2659564 4 5 (68374803322184) box36647_11_gram489 box36647_11_gram490
private theorem box36647_11_gram488_checked : box36647_11_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram484_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram488_run box36647_11_gram488_left_eq box36647_11_gram488_right_eq box36647_11_gram489_checked box36647_11_gram490_checked

def box36647_11_gram484 : Tree 11 := .split 13 0x31206372a0525021215442a621a6a46561949154a49698649564 5 6 (112041907122222) box36647_11_gram485 box36647_11_gram488
private theorem box36647_11_gram484_checked : box36647_11_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram483_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram484_run box36647_11_gram484_left_eq box36647_11_gram484_right_eq box36647_11_gram485_checked box36647_11_gram488_checked

private def box36647_11_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram483_right.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a2656154a45261526542425142a62154a452425142a621a6a4656194))).map Grid.toRows)
private def box36647_11_gram491_run0 : Option (Grid 11) := box36647_11_gram491_run0Rows.map Grid.ofRows
private theorem box36647_11_gram491_run0_eq : (box36647_11_gram483_right.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a2656154a45261526542425142a62154a452425142a621a6a4656194)) = box36647_11_gram491_run0 := by decide +kernel

private def box36647_11_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram491_run0.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a2656154a452615265424251))).map Grid.toRows)
private def box36647_11_gram491_run8 : Option (Grid 11) := box36647_11_gram491_run8Rows.map Grid.ofRows
private theorem box36647_11_gram491_run8_eq : (box36647_11_gram491_run0.bind (run row36647Orientation.signs 8 0x5164615464526542546142a6a465a2656154a452615265424251)) = box36647_11_gram491_run8 := by decide +kernel

private def box36647_11_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram491_run8.bind (run row36647Orientation.signs 5 0x51646154645265425461))).map Grid.toRows)
private def box36647_11_gram491_run16 : Option (Grid 11) := box36647_11_gram491_run16Rows.map Grid.ofRows
private theorem box36647_11_gram491_run16_eq : (box36647_11_gram491_run8.bind (run row36647Orientation.signs 5 0x51646154645265425461)) = box36647_11_gram491_run16 := by decide +kernel

private theorem box36647_11_gram491_run : box36647_11_gram483_right.bind (run row36647Orientation.signs 21 0x5164615464526542546142a6a465a2656154a45261526542425142a62154a452425142a621a6a4656194) = box36647_11_gram491_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x5164615464526542546142a6a465a2656154a45261526542425142a62154a452425142a621a6a4656194 box36647_11_gram491_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x5164615464526542546142a6a465a2656154a452615265424251 box36647_11_gram491_run8_eq (box36647_11_gram491_run16_eq))

def box36647_11_gram491 : Tree 11 := .close 21 0x5164615464526542546142a6a465a2656154a45261526542425142a62154a452425142a621a6a4656194
private theorem box36647_11_gram491_checked : box36647_11_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram483_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram491_run (by decide +kernel)

def box36647_11_gram483 : Tree 11 := .split 2 0x91549564 4 6 (-186899799350857) box36647_11_gram484 box36647_11_gram491
private theorem box36647_11_gram483_checked : box36647_11_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram473_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram483_run box36647_11_gram483_left_eq box36647_11_gram483_right_eq box36647_11_gram484_checked box36647_11_gram491_checked

def box36647_11_gram473 : Tree 11 := .split 2 0x42a6a265 4 5 (62136645636465) box36647_11_gram474 box36647_11_gram483
theorem box36647_11_gram473_checked : box36647_11_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram472_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram473_run box36647_11_gram473_left_eq box36647_11_gram473_right_eq box36647_11_gram474_checked box36647_11_gram483_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
