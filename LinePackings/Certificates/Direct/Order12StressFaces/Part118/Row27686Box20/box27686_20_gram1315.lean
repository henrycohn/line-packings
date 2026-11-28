module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1314_left.bind (run row27686Orientation.signs 8 0x63723210217321303210213032102173))).map Grid.toRows)
private def box27686_20_gram1315_run0 : Option (Grid 12) := box27686_20_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1315_run0_eq : (box27686_20_gram1314_left.bind (run row27686Orientation.signs 8 0x63723210217321303210213032102173)) = box27686_20_gram1315_run0 := by decide +kernel

private theorem box27686_20_gram1315_run : box27686_20_gram1314_left.bind (run row27686Orientation.signs 8 0x63723210217321303210213032102173) = box27686_20_gram1315_run0 :=
  box27686_20_gram1315_run0_eq

private def box27686_20_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1315_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1315_left : Option (Grid 12) := box27686_20_gram1315_leftRows.map Grid.ofRows
private theorem box27686_20_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1315_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1315_left := by decide +kernel

private def box27686_20_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1315_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1315_right : Option (Grid 12) := box27686_20_gram1315_rightRows.map Grid.ofRows
private theorem box27686_20_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1315_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1315_right := by decide +kernel

private def box27686_20_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1315_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a653635232105273217332102173321021733210217332102173321021733210857321735371a3419731403187a3914375a1a471a371437170312130))).map Grid.toRows)
private def box27686_20_gram1316_run0 : Option (Grid 12) := box27686_20_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1316_run0_eq : (box27686_20_gram1315_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a653635232105273217332102173321021733210217332102173321021733210857321735371a3419731403187a3914375a1a471a371437170312130)) = box27686_20_gram1316_run0 := by decide +kernel

private def box27686_20_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1316_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_20_gram1316_run32 : Option (Grid 12) := box27686_20_gram1316_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1316_run32_eq : (box27686_20_gram1316_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_20_gram1316_run32 := by decide +kernel

private theorem box27686_20_gram1316_run : box27686_20_gram1315_left.bind (run row27686Orientation.signs 33 0x61a5a2732173a653635232105273217332102173321021733210217332102173321021733210857321735371a3419731403187a3914375a1a471a371437170312130) = box27686_20_gram1316_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a2732173a653635232105273217332102173321021733210217332102173321021733210857321735371a3419731403187a3914375a1a471a371437170312130 box27686_20_gram1316_run0_eq (box27686_20_gram1316_run32_eq)

private def box27686_20_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1316_run32 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1316_left : Option (Grid 12) := box27686_20_gram1316_leftRows.map Grid.ofRows
private theorem box27686_20_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1316_run32 0 0 1 10 (127298699148774) false = box27686_20_gram1316_left := by decide +kernel

private def box27686_20_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1316_run32 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1316_right : Option (Grid 12) := box27686_20_gram1316_rightRows.map Grid.ofRows
private theorem box27686_20_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1316_run32 0 0 1 10 (127298699148774) true = box27686_20_gram1316_right := by decide +kernel

private def box27686_20_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1316_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783a2738273817321738073765363528471a341a6219840321084a761a587a380a38493a27352732173a07380739853954387a175a154a1a471a371a341a6213210))).map Grid.toRows)
private def box27686_20_gram1317_run0 : Option (Grid 12) := box27686_20_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1317_run0_eq : (box27686_20_gram1316_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783a2738273817321738073765363528471a341a6219840321084a761a587a380a38493a27352732173a07380739853954387a175a154a1a471a371a341a6213210)) = box27686_20_gram1317_run0 := by decide +kernel

private def box27686_20_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1317_run0.bind (run row27686Orientation.signs 19 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783))).map Grid.toRows)
private def box27686_20_gram1317_run32 : Option (Grid 12) := box27686_20_gram1317_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1317_run32_eq : (box27686_20_gram1317_run0.bind (run row27686Orientation.signs 19 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783)) = box27686_20_gram1317_run32 := by decide +kernel

private theorem box27686_20_gram1317_run : box27686_20_gram1316_left.bind (run row27686Orientation.signs 51 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783a2738273817321738073765363528471a341a6219840321084a761a587a380a38493a27352732173a07380739853954387a175a154a1a471a371a341a6213210) = box27686_20_gram1317_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783a2738273817321738073765363528471a341a6219840321084a761a587a380a38493a27352732173a07380739853954387a175a154a1a471a371a341a6213210 box27686_20_gram1317_run0_eq (box27686_20_gram1317_run32_eq)

def box27686_20_gram1317 : Tree 12 := .close 51 0x8162826186b996b898b661a5817387a19671a621862176219840914061a587a382a384939783a2738273817321738073765363528471a341a6219840321084a761a587a380a38493a27352732173a07380739853954387a175a154a1a471a371a341a6213210
private theorem box27686_20_gram1317_checked : box27686_20_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1316_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1317_run (by decide +kernel)

private def box27686_20_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1316_right.bind (run row27686Orientation.signs 21 0xa94061a5a983a621984084a761a587a38493a341a621984084a761a5a273a0738073765387a1a471a371))).map Grid.toRows)
private def box27686_20_gram1318_run0 : Option (Grid 12) := box27686_20_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1318_run0_eq : (box27686_20_gram1316_right.bind (run row27686Orientation.signs 21 0xa94061a5a983a621984084a761a587a38493a341a621984084a761a5a273a0738073765387a1a471a371)) = box27686_20_gram1318_run0 := by decide +kernel

private theorem box27686_20_gram1318_run : box27686_20_gram1316_right.bind (run row27686Orientation.signs 21 0xa94061a5a983a621984084a761a587a38493a341a621984084a761a5a273a0738073765387a1a471a371) = box27686_20_gram1318_run0 :=
  box27686_20_gram1318_run0_eq

private def box27686_20_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1318_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1318_left : Option (Grid 12) := box27686_20_gram1318_leftRows.map Grid.ofRows
private theorem box27686_20_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1318_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1318_left := by decide +kernel

private def box27686_20_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1318_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1318_right : Option (Grid 12) := box27686_20_gram1318_rightRows.map Grid.ofRows
private theorem box27686_20_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1318_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1318_right := by decide +kernel

private def box27686_20_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1318_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6862163219840321086b961a590a38493a983827381732173807382a19671847197314031a6217621a94098409140321084a787a390a380a38493a9832173a0739143a37143717031))).map Grid.toRows)
private def box27686_20_gram1319_run0 : Option (Grid 12) := box27686_20_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1319_run0_eq : (box27686_20_gram1318_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6862163219840321086b961a590a38493a983827381732173807382a19671847197314031a6217621a94098409140321084a787a390a380a38493a9832173a0739143a37143717031)) = box27686_20_gram1319_run0 := by decide +kernel

private def box27686_20_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1319_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b68621632198403210))).map Grid.toRows)
private def box27686_20_gram1319_run32 : Option (Grid 12) := box27686_20_gram1319_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1319_run32_eq : (box27686_20_gram1319_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b68621632198403210)) = box27686_20_gram1319_run32 := by decide +kernel

private theorem box27686_20_gram1319_run : box27686_20_gram1318_left.bind (run row27686Orientation.signs 39 0x63b8b39898b6862163219840321086b961a590a38493a983827381732173807382a19671847197314031a6217621a94098409140321084a787a390a380a38493a9832173a0739143a37143717031) = box27686_20_gram1319_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b6862163219840321086b961a590a38493a983827381732173807382a19671847197314031a6217621a94098409140321084a787a390a380a38493a9832173a0739143a37143717031 box27686_20_gram1319_run0_eq (box27686_20_gram1319_run32_eq)

def box27686_20_gram1319 : Tree 12 := .close 39 0x63b8b39898b6862163219840321086b961a590a38493a983827381732173807382a19671847197314031a6217621a94098409140321084a787a390a380a38493a9832173a0739143a37143717031
private theorem box27686_20_gram1319_checked : box27686_20_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1319_run (by decide +kernel)

private def box27686_20_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1318_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a598738273817396719731a6218621762198409140321084a787a390a380a38493a273827381732173a0739143a37143717031))).map Grid.toRows)
private def box27686_20_gram1320_run0 : Option (Grid 12) := box27686_20_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1320_run0_eq : (box27686_20_gram1318_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a598738273817396719731a6218621762198409140321084a787a390a380a38493a273827381732173a0739143a37143717031)) = box27686_20_gram1320_run0 := by decide +kernel

private theorem box27686_20_gram1320_run : box27686_20_gram1318_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a598738273817396719731a6218621762198409140321084a787a390a380a38493a273827381732173a0739143a37143717031) = box27686_20_gram1320_run0 :=
  box27686_20_gram1320_run0_eq

def box27686_20_gram1320 : Tree 12 := .close 32 0x81628132826186b996b898b661a598738273817396719731a6218621762198409140321084a787a390a380a38493a273827381732173a0739143a37143717031
private theorem box27686_20_gram1320_checked : box27686_20_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1320_run (by decide +kernel)

def box27686_20_gram1318 : Tree 12 := .split 21 0xa94061a5a983a621984084a761a587a38493a341a621984084a761a5a273a0738073765387a1a471a371 3 7 (23527166248751) box27686_20_gram1319 box27686_20_gram1320
private theorem box27686_20_gram1318_checked : box27686_20_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1316_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1318_run box27686_20_gram1318_left_eq box27686_20_gram1318_right_eq box27686_20_gram1319_checked box27686_20_gram1320_checked

def box27686_20_gram1316 : Tree 12 := .split 33 0x61a5a2732173a653635232105273217332102173321021733210217332102173321021733210857321735371a3419731403187a3914375a1a471a371437170312130 1 10 (127298699148774) box27686_20_gram1317 box27686_20_gram1318
private theorem box27686_20_gram1316_checked : box27686_20_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1315_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1316_run box27686_20_gram1316_left_eq box27686_20_gram1316_right_eq box27686_20_gram1317_checked box27686_20_gram1318_checked

private def box27686_20_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1315_right.bind (run row27686Orientation.signs 32 0x76212130321061a5a62121303210a27321736152914021303210857352732173765353719741973140312130321087a32173914387a175a1a371437170312130))).map Grid.toRows)
private def box27686_20_gram1321_run0 : Option (Grid 12) := box27686_20_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1321_run0_eq : (box27686_20_gram1315_right.bind (run row27686Orientation.signs 32 0x76212130321061a5a62121303210a27321736152914021303210857352732173765353719741973140312130321087a32173914387a175a1a371437170312130)) = box27686_20_gram1321_run0 := by decide +kernel

private theorem box27686_20_gram1321_run : box27686_20_gram1315_right.bind (run row27686Orientation.signs 32 0x76212130321061a5a62121303210a27321736152914021303210857352732173765353719741973140312130321087a32173914387a175a1a371437170312130) = box27686_20_gram1321_run0 :=
  box27686_20_gram1321_run0_eq

private def box27686_20_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1321_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1321_left : Option (Grid 12) := box27686_20_gram1321_leftRows.map Grid.ofRows
private theorem box27686_20_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1321_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1321_left := by decide +kernel

private def box27686_20_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1321_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1321_right : Option (Grid 12) := box27686_20_gram1321_rightRows.map Grid.ofRows
private theorem box27686_20_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1321_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1321_right := by decide +kernel

private def box27686_20_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1321_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a38287329671826197318621984086b996b898b686a561a582a38493857382738173807396715371a621984084a761a587a380a38493a273a07380739853954387a185a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_20_gram1322_run0 : Option (Grid 12) := box27686_20_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1322_run0_eq : (box27686_20_gram1321_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a073a38287329671826197318621984086b996b898b686a561a582a38493857382738173807396715371a621984084a761a587a380a38493a273a07380739853954387a185a175a154a1a471a371a621)) = box27686_20_gram1322_run0 := by decide +kernel

private def box27686_20_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1322_run0.bind (run row27686Orientation.signs 13 0x409884a798b687a380a3a073a382873296718261973186219840))).map Grid.toRows)
private def box27686_20_gram1322_run32 : Option (Grid 12) := box27686_20_gram1322_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1322_run32_eq : (box27686_20_gram1322_run0.bind (run row27686Orientation.signs 13 0x409884a798b687a380a3a073a382873296718261973186219840)) = box27686_20_gram1322_run32 := by decide +kernel

private theorem box27686_20_gram1322_run : box27686_20_gram1321_left.bind (run row27686Orientation.signs 45 0x409884a798b687a380a3a073a38287329671826197318621984086b996b898b686a561a582a38493857382738173807396715371a621984084a761a587a380a38493a273a07380739853954387a185a175a154a1a471a371a621) = box27686_20_gram1322_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409884a798b687a380a3a073a38287329671826197318621984086b996b898b686a561a582a38493857382738173807396715371a621984084a761a587a380a38493a273a07380739853954387a185a175a154a1a471a371a621 box27686_20_gram1322_run0_eq (box27686_20_gram1322_run32_eq)

def box27686_20_gram1322 : Tree 12 := .close 45 0x409884a798b687a380a3a073a38287329671826197318621984086b996b898b686a561a582a38493857382738173807396715371a621984084a761a587a380a38493a273a07380739853954387a185a175a154a1a471a371a621
private theorem box27686_20_gram1322_checked : box27686_20_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1321_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1322_run (by decide +kernel)

private def box27686_20_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1321_right.bind (run row27686Orientation.signs 15 0xa94061a5a0514031a62143a7a97487a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1323_run0 : Option (Grid 12) := box27686_20_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1323_run0_eq : (box27686_20_gram1321_right.bind (run row27686Orientation.signs 15 0xa94061a5a0514031a62143a7a97487a3a273a073507387a175a1a471a371)) = box27686_20_gram1323_run0 := by decide +kernel

private theorem box27686_20_gram1323_run : box27686_20_gram1321_right.bind (run row27686Orientation.signs 15 0xa94061a5a0514031a62143a7a97487a3a273a073507387a175a1a471a371) = box27686_20_gram1323_run0 :=
  box27686_20_gram1323_run0_eq

private def box27686_20_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1323_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1323_left : Option (Grid 12) := box27686_20_gram1323_leftRows.map Grid.ofRows
private theorem box27686_20_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1323_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1323_left := by decide +kernel

private def box27686_20_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1323_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1323_right : Option (Grid 12) := box27686_20_gram1323_rightRows.map Grid.ofRows
private theorem box27686_20_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1323_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1323_right := by decide +kernel

private def box27686_20_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1323_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273527381732173807398539543914382a19671547197314031a6218621762191402130321084a743a787a390a38573a27382732173a0739143a371537143717031))).map Grid.toRows)
private def box27686_20_gram1324_run0 : Option (Grid 12) := box27686_20_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1324_run0_eq : (box27686_20_gram1323_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273527381732173807398539543914382a19671547197314031a6218621762191402130321084a743a787a390a38573a27382732173a0739143a371537143717031)) = box27686_20_gram1324_run0 := by decide +kernel

private def box27686_20_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1324_run0.bind (run row27686Orientation.signs 16 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273))).map Grid.toRows)
private def box27686_20_gram1324_run32 : Option (Grid 12) := box27686_20_gram1324_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1324_run32_eq : (box27686_20_gram1324_run0.bind (run row27686Orientation.signs 16 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273)) = box27686_20_gram1324_run32 := by decide +kernel

private theorem box27686_20_gram1324_run : box27686_20_gram1323_left.bind (run row27686Orientation.signs 48 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273527381732173807398539543914382a19671547197314031a6218621762191402130321084a743a787a390a38573a27382732173a0739143a371537143717031) = box27686_20_gram1324_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273527381732173807398539543914382a19671547197314031a6218621762191402130321084a743a787a390a38573a27382732173a0739143a371537143717031 box27686_20_gram1324_run0_eq (box27686_20_gram1324_run32_eq)

def box27686_20_gram1324 : Tree 12 := .close 48 0x536263b996b8b39898b6967186217621984091402130321086b998b661a58273527381732173807398539543914382a19671547197314031a6218621762191402130321084a743a787a390a38573a27382732173a0739143a371537143717031
private theorem box27686_20_gram1324_checked : box27686_20_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1324_run (by decide +kernel)

private def box27686_20_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1323_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b998b661a590a38273817321738073914382a1967197314031a62186217621a94098409140321084a743a787a390a380a3a27382732173a07380739143a37143717031))).map Grid.toRows)
private def box27686_20_gram1325_run0 : Option (Grid 12) := box27686_20_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1325_run0_eq : (box27686_20_gram1323_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b998b661a590a38273817321738073914382a1967197314031a62186217621a94098409140321084a743a787a390a380a3a27382732173a07380739143a37143717031)) = box27686_20_gram1325_run0 := by decide +kernel

private def box27686_20_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1325_run0.bind (run row27686Orientation.signs 10 0x96b898b696719731862176219840914086b998b6))).map Grid.toRows)
private def box27686_20_gram1325_run32 : Option (Grid 12) := box27686_20_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1325_run32_eq : (box27686_20_gram1325_run0.bind (run row27686Orientation.signs 10 0x96b898b696719731862176219840914086b998b6)) = box27686_20_gram1325_run32 := by decide +kernel

private theorem box27686_20_gram1325_run : box27686_20_gram1323_right.bind (run row27686Orientation.signs 42 0x96b898b696719731862176219840914086b998b661a590a38273817321738073914382a1967197314031a62186217621a94098409140321084a743a787a390a380a3a27382732173a07380739143a37143717031) = box27686_20_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696719731862176219840914086b998b661a590a38273817321738073914382a1967197314031a62186217621a94098409140321084a743a787a390a380a3a27382732173a07380739143a37143717031 box27686_20_gram1325_run0_eq (box27686_20_gram1325_run32_eq)

def box27686_20_gram1325 : Tree 12 := .close 42 0x96b898b696719731862176219840914086b998b661a590a38273817321738073914382a1967197314031a62186217621a94098409140321084a743a787a390a380a3a27382732173a07380739143a37143717031
private theorem box27686_20_gram1325_checked : box27686_20_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1323_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1325_run (by decide +kernel)

def box27686_20_gram1323 : Tree 12 := .split 15 0xa94061a5a0514031a62143a7a97487a3a273a073507387a175a1a471a371 3 7 (23527166248751) box27686_20_gram1324 box27686_20_gram1325
private theorem box27686_20_gram1323_checked : box27686_20_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1321_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1323_run box27686_20_gram1323_left_eq box27686_20_gram1323_right_eq box27686_20_gram1324_checked box27686_20_gram1325_checked

def box27686_20_gram1321 : Tree 12 := .split 32 0x76212130321061a5a62121303210a27321736152914021303210857352732173765353719741973140312130321087a32173914387a175a1a371437170312130 1 10 (127298699148774) box27686_20_gram1322 box27686_20_gram1323
private theorem box27686_20_gram1321_checked : box27686_20_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1315_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1321_run box27686_20_gram1321_left_eq box27686_20_gram1321_right_eq box27686_20_gram1322_checked box27686_20_gram1323_checked

def box27686_20_gram1315 : Tree 12 := .split 8 0x63723210217321303210213032102173 1 7 (-58767201607449) box27686_20_gram1316 box27686_20_gram1321
theorem box27686_20_gram1315_checked : box27686_20_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1314_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1315_run box27686_20_gram1315_left_eq box27686_20_gram1315_right_eq box27686_20_gram1316_checked box27686_20_gram1321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
