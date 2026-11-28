module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram738_left.bind (run row27686Orientation.signs 9 0x615221303210a27352732173213032102173))).map Grid.toRows)
private def box27686_23_gram739_run0 : Option (Grid 12) := box27686_23_gram739_run0Rows.map Grid.ofRows
private theorem box27686_23_gram739_run0_eq : (box27686_23_gram738_left.bind (run row27686Orientation.signs 9 0x615221303210a27352732173213032102173)) = box27686_23_gram739_run0 := by decide +kernel

private theorem box27686_23_gram739_run : box27686_23_gram738_left.bind (run row27686Orientation.signs 9 0x615221303210a27352732173213032102173) = box27686_23_gram739_run0 :=
  box27686_23_gram739_run0_eq

private def box27686_23_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram739_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram739_left : Option (Grid 12) := box27686_23_gram739_leftRows.map Grid.ofRows
private theorem box27686_23_gram739_left_eq : splitChild? row27686Orientation.signs box27686_23_gram739_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram739_left := by decide +kernel

private def box27686_23_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram739_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram739_right : Option (Grid 12) := box27686_23_gram739_rightRows.map Grid.ofRows
private theorem box27686_23_gram739_right_eq : splitChild? row27686Orientation.signs box27686_23_gram739_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram739_right := by decide +kernel

private def box27686_23_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram739_left.bind (run row27686Orientation.signs 29 0x63717632a94061a5957463528571547153714031a621321061a587a375a3a27352732173a073914375a1a471a371537143717031a62121303210))).map Grid.toRows)
private def box27686_23_gram740_run0 : Option (Grid 12) := box27686_23_gram740_run0Rows.map Grid.ofRows
private theorem box27686_23_gram740_run0_eq : (box27686_23_gram739_left.bind (run row27686Orientation.signs 29 0x63717632a94061a5957463528571547153714031a621321061a587a375a3a27352732173a073914375a1a471a371537143717031a62121303210)) = box27686_23_gram740_run0 := by decide +kernel

private theorem box27686_23_gram740_run : box27686_23_gram739_left.bind (run row27686Orientation.signs 29 0x63717632a94061a5957463528571547153714031a621321061a587a375a3a27352732173a073914375a1a471a371537143717031a62121303210) = box27686_23_gram740_run0 :=
  box27686_23_gram740_run0_eq

private def box27686_23_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram740_run0 0 0 1 10 (124533535333562) false).map Grid.toRows)
private def box27686_23_gram740_left : Option (Grid 12) := box27686_23_gram740_leftRows.map Grid.ofRows
private theorem box27686_23_gram740_left_eq : splitChild? row27686Orientation.signs box27686_23_gram740_run0 0 0 1 10 (124533535333562) false = box27686_23_gram740_left := by decide +kernel

private def box27686_23_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram740_run0 0 0 1 10 (124533535333562) true).map Grid.toRows)
private def box27686_23_gram740_right : Option (Grid 12) := box27686_23_gram740_rightRows.map Grid.ofRows
private theorem box27686_23_gram740_right_eq : splitChild? row27686Orientation.signs box27686_23_gram740_run0 0 0 1 10 (124533535333562) true = box27686_23_gram740_right := by decide +kernel

private def box27686_23_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram740_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a3a98363528621a9409840961061a582a390a38493a9838273527381738073605284715371a031a621a940984084a761a587a390a380a38493a983a273a07380739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_23_gram741_run0 : Option (Grid 12) := box27686_23_gram741_run0Rows.map Grid.ofRows
private theorem box27686_23_gram741_run0_eq : (box27686_23_gram740_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a3a98363528621a9409840961061a582a390a38493a9838273527381738073605284715371a031a621a940984084a761a587a390a380a38493a983a273a07380739853954387a175a154a1a471a371a621)) = box27686_23_gram741_run0 := by decide +kernel

private def box27686_23_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram741_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696a3a98363528621a9409840961061a582a3))).map Grid.toRows)
private def box27686_23_gram741_run32 : Option (Grid 12) := box27686_23_gram741_run32Rows.map Grid.ofRows
private theorem box27686_23_gram741_run32_eq : (box27686_23_gram741_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696a3a98363528621a9409840961061a582a3)) = box27686_23_gram741_run32 := by decide +kernel

private theorem box27686_23_gram741_run : box27686_23_gram740_left.bind (run row27686Orientation.signs 44 0x86b996b898b696a3a98363528621a9409840961061a582a390a38493a9838273527381738073605284715371a031a621a940984084a761a587a390a380a38493a983a273a07380739853954387a175a154a1a471a371a621) = box27686_23_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696a3a98363528621a9409840961061a582a390a38493a9838273527381738073605284715371a031a621a940984084a761a587a390a380a38493a983a273a07380739853954387a175a154a1a471a371a621 box27686_23_gram741_run0_eq (box27686_23_gram741_run32_eq)

def box27686_23_gram741 : Tree 12 := .close 44 0x86b996b898b696a3a98363528621a9409840961061a582a390a38493a9838273527381738073605284715371a031a621a940984084a761a587a390a380a38493a983a273a07380739853954387a175a154a1a471a371a621
private theorem box27686_23_gram741_checked : box27686_23_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram741_run (by decide +kernel)

private def box27686_23_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram740_right.bind (run row27686Orientation.signs 20 0xa94061a575a390a39853954360525371a051a621a9408573a2735273507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram742_run0 : Option (Grid 12) := box27686_23_gram742_run0Rows.map Grid.ofRows
private theorem box27686_23_gram742_run0_eq : (box27686_23_gram740_right.bind (run row27686Orientation.signs 20 0xa94061a575a390a39853954360525371a051a621a9408573a2735273507387a175a154a1a471a371)) = box27686_23_gram742_run0 := by decide +kernel

private theorem box27686_23_gram742_run : box27686_23_gram740_right.bind (run row27686Orientation.signs 20 0xa94061a575a390a39853954360525371a051a621a9408573a2735273507387a175a154a1a471a371) = box27686_23_gram742_run0 :=
  box27686_23_gram742_run0_eq

private def box27686_23_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram742_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram742_left : Option (Grid 12) := box27686_23_gram742_leftRows.map Grid.ofRows
private theorem box27686_23_gram742_left_eq : splitChild? row27686Orientation.signs box27686_23_gram742_run0 0 0 3 7 (1088028038546) false = box27686_23_gram742_left := by decide +kernel

private def box27686_23_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram742_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram742_right : Option (Grid 12) := box27686_23_gram742_rightRows.map Grid.ofRows
private theorem box27686_23_gram742_right_eq : splitChild? row27686Orientation.signs box27686_23_gram742_run0 0 0 3 7 (1088028038546) true = box27686_23_gram742_right := by decide +kernel

private def box27686_23_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram742_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a2738273527381739562965282a18471a940984021309610321084a7957487a375a392a390a380a38493a983a27352732173a0738073954391437032a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram743_run0 : Option (Grid 12) := box27686_23_gram743_run0Rows.map Grid.ofRows
private theorem box27686_23_gram743_run0_eq : (box27686_23_gram742_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a2738273527381739562965282a18471a940984021309610321084a7957487a375a392a390a380a38493a983a27352732173a0738073954391437032a3715371437197317031)) = box27686_23_gram743_run0 := by decide +kernel

private def box27686_23_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram743_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a27382735273))).map Grid.toRows)
private def box27686_23_gram743_run32 : Option (Grid 12) := box27686_23_gram743_run32Rows.map Grid.ofRows
private theorem box27686_23_gram743_run32_eq : (box27686_23_gram743_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a27382735273)) = box27686_23_gram743_run32 := by decide +kernel

private theorem box27686_23_gram743_run : box27686_23_gram742_left.bind (run row27686Orientation.signs 49 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a2738273527381739562965282a18471a940984021309610321084a7957487a375a392a390a380a38493a983a27352732173a0738073954391437032a3715371437197317031) = box27686_23_gram743_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a2738273527381739562965282a18471a940984021309610321084a7957487a375a392a390a380a38493a983a27352732173a0738073954391437032a3715371437197317031 box27686_23_gram743_run0_eq (box27686_23_gram743_run32_eq)

def box27686_23_gram743 : Tree 12 := .close 49 0x63b8b39898b69652635253718621984086b992a382a390a38493a983a2738273527381739562965282a18471a940984021309610321084a7957487a375a392a390a380a38493a983a27352732173a0738073954391437032a3715371437197317031
private theorem box27686_23_gram743_checked : box27686_23_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram742_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram743_run (by decide +kernel)

private def box27686_23_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram742_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b686a561a5857382739652a621984021309610321084a7957497a387a375a392a390a380a38493a983a27352732173a073807395439143a37143719731))).map Grid.toRows)
private def box27686_23_gram744_run0 : Option (Grid 12) := box27686_23_gram744_run0Rows.map Grid.ofRows
private theorem box27686_23_gram744_run0_eq : (box27686_23_gram742_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b686a561a5857382739652a621984021309610321084a7957497a387a375a392a390a380a38493a983a27352732173a073807395439143a37143719731)) = box27686_23_gram744_run0 := by decide +kernel

private def box27686_23_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram744_run0.bind (run row27686Orientation.signs 4 0x81628132826186b9))).map Grid.toRows)
private def box27686_23_gram744_run32 : Option (Grid 12) := box27686_23_gram744_run32Rows.map Grid.ofRows
private theorem box27686_23_gram744_run32_eq : (box27686_23_gram744_run0.bind (run row27686Orientation.signs 4 0x81628132826186b9)) = box27686_23_gram744_run32 := by decide +kernel

private theorem box27686_23_gram744_run : box27686_23_gram742_right.bind (run row27686Orientation.signs 36 0x81628132826186b996b898b686a561a5857382739652a621984021309610321084a7957497a387a375a392a390a380a38493a983a27352732173a073807395439143a37143719731) = box27686_23_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81628132826186b996b898b686a561a5857382739652a621984021309610321084a7957497a387a375a392a390a380a38493a983a27352732173a073807395439143a37143719731 box27686_23_gram744_run0_eq (box27686_23_gram744_run32_eq)

def box27686_23_gram744 : Tree 12 := .close 36 0x81628132826186b996b898b686a561a5857382739652a621984021309610321084a7957497a387a375a392a390a380a38493a983a27352732173a073807395439143a37143719731
private theorem box27686_23_gram744_checked : box27686_23_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram742_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram744_run (by decide +kernel)

def box27686_23_gram742 : Tree 12 := .split 20 0xa94061a575a390a39853954360525371a051a621a9408573a2735273507387a175a154a1a471a371 3 7 (1088028038546) box27686_23_gram743 box27686_23_gram744
private theorem box27686_23_gram742_checked : box27686_23_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram740_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram742_run box27686_23_gram742_left_eq box27686_23_gram742_right_eq box27686_23_gram743_checked box27686_23_gram744_checked

def box27686_23_gram740 : Tree 12 := .split 29 0x63717632a94061a5957463528571547153714031a621321061a587a375a3a27352732173a073914375a1a471a371537143717031a62121303210 1 10 (124533535333562) box27686_23_gram741 box27686_23_gram742
private theorem box27686_23_gram740_checked : box27686_23_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram740_run box27686_23_gram740_left_eq box27686_23_gram740_right_eq box27686_23_gram741_checked box27686_23_gram742_checked

private def box27686_23_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram739_right.bind (run row27686Orientation.signs 32 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621a021602150212130321061a5a27352732173a073a6212130321061a5a27321734031a6212130321087a375a32173914387a175a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram745_run0 : Option (Grid 12) := box27686_23_gram745_run0Rows.map Grid.ofRows
private theorem box27686_23_gram745_run0_eq : (box27686_23_gram739_right.bind (run row27686Orientation.signs 32 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621a021602150212130321061a5a27352732173a073a6212130321061a5a27321734031a6212130321087a375a32173914387a175a1a471a3715371437197317031)) = box27686_23_gram745_run0 := by decide +kernel

private def box27686_23_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram745_run0.bind (run row27686Orientation.signs 30 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621))).map Grid.toRows)
private def box27686_23_gram745_run32 : Option (Grid 12) := box27686_23_gram745_run32Rows.map Grid.ofRows
private theorem box27686_23_gram745_run32_eq : (box27686_23_gram745_run0.bind (run row27686Orientation.signs 30 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621)) = box27686_23_gram745_run32 := by decide +kernel

private theorem box27686_23_gram745_run : box27686_23_gram739_right.bind (run row27686Orientation.signs 62 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621a021602150212130321061a5a27352732173a073a6212130321061a5a27321734031a6212130321087a375a32173914387a175a1a471a3715371437197317031) = box27686_23_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621a021602150212130321061a5a27352732173a073a6212130321061a5a27321734031a6212130321087a375a32173914387a175a1a471a3715371437197317031 box27686_23_gram745_run0_eq (box27686_23_gram745_run32_eq)

private def box27686_23_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram745_run32 0 0 1 10 (124533535333562) false).map Grid.toRows)
private def box27686_23_gram745_left : Option (Grid 12) := box27686_23_gram745_leftRows.map Grid.ofRows
private theorem box27686_23_gram745_left_eq : splitChild? row27686Orientation.signs box27686_23_gram745_run32 0 0 1 10 (124533535333562) false = box27686_23_gram745_left := by decide +kernel

private def box27686_23_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram745_run32 0 0 1 10 (124533535333562) true).map Grid.toRows)
private def box27686_23_gram745_right : Option (Grid 12) := box27686_23_gram745_rightRows.map Grid.ofRows
private theorem box27686_23_gram745_right_eq : splitChild? row27686Orientation.signs box27686_23_gram745_run32 0 0 1 10 (124533535333562) true = box27686_23_gram745_right := by decide +kernel

private def box27686_23_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram745_left.bind (run row27686Orientation.signs 32 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a390a38493a9838273817380738671a6217621a021a9409840961084a761a587a390a380a38493a983a27380739853954387a154a1a471a371a621a0216021a940))).map Grid.toRows)
private def box27686_23_gram746_run0 : Option (Grid 12) := box27686_23_gram746_run0Rows.map Grid.ofRows
private theorem box27686_23_gram746_run0_eq : (box27686_23_gram745_left.bind (run row27686Orientation.signs 32 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a390a38493a9838273817380738671a6217621a021a9409840961084a761a587a390a380a38493a983a27380739853954387a154a1a471a371a621a0216021a940)) = box27686_23_gram746_run0 := by decide +kernel

private def box27686_23_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram746_run0.bind (run row27686Orientation.signs 24 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a3))).map Grid.toRows)
private def box27686_23_gram746_run32 : Option (Grid 12) := box27686_23_gram746_run32Rows.map Grid.ofRows
private theorem box27686_23_gram746_run32_eq : (box27686_23_gram746_run0.bind (run row27686Orientation.signs 24 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a3)) = box27686_23_gram746_run32 := by decide +kernel

private theorem box27686_23_gram746_run : box27686_23_gram745_left.bind (run row27686Orientation.signs 56 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a390a38493a9838273817380738671a6217621a021a9409840961084a761a587a390a380a38493a983a27380739853954387a154a1a471a371a621a0216021a940) = box27686_23_gram746_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a390a38493a9838273817380738671a6217621a021a9409840961084a761a587a390a380a38493a983a27380739853954387a154a1a471a371a621a0216021a940 box27686_23_gram746_run0_eq (box27686_23_gram746_run32_eq)

def box27686_23_gram746 : Tree 12 := .close 56 0x429884a798b687a396a382a384939283a273a382637287328261a621862176216321a940984086b996b898b661a582a390a38493a9838273817380738671a6217621a021a9409840961084a761a587a390a380a38493a983a27380739853954387a154a1a471a371a621a0216021a940
private theorem box27686_23_gram746_checked : box27686_23_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram745_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram746_run (by decide +kernel)

private def box27686_23_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram745_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a940961086b998b661a596a390a38273527398539543637254715371a62186216321a0216021a94061a587a390a3b7838573a27387a175a182a1a471a371a621a021a940))).map Grid.toRows)
private def box27686_23_gram747_run0 : Option (Grid 12) := box27686_23_gram747_run0Rows.map Grid.ofRows
private theorem box27686_23_gram747_run0_eq : (box27686_23_gram745_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a940961086b998b661a596a390a38273527398539543637254715371a62186216321a0216021a94061a587a390a3b7838573a27387a175a182a1a471a371a621a021a940)) = box27686_23_gram747_run0 := by decide +kernel

private def box27686_23_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram747_run0.bind (run row27686Orientation.signs 27 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a9409610))).map Grid.toRows)
private def box27686_23_gram747_run32 : Option (Grid 12) := box27686_23_gram747_run32Rows.map Grid.ofRows
private theorem box27686_23_gram747_run32_eq : (box27686_23_gram747_run0.bind (run row27686Orientation.signs 27 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a9409610)) = box27686_23_gram747_run32 := by decide +kernel

private theorem box27686_23_gram747_run : box27686_23_gram745_right.bind (run row27686Orientation.signs 59 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a940961086b998b661a596a390a38273527398539543637254715371a62186216321a0216021a94061a587a390a3b7838573a27387a175a182a1a471a371a621a021a940) = box27686_23_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a940961086b998b661a596a390a38273527398539543637254715371a62186216321a0216021a94061a587a390a3b7838573a27387a175a182a1a471a371a621a021a940 box27686_23_gram747_run0_eq (box27686_23_gram747_run32_eq)

def box27686_23_gram747 : Tree 12 := .close 59 0x63b996b898b6b376b79463949753956264716490964086b9b39898b661a592a390a3649376326471a6218621762163216021a940961086b998b661a596a390a38273527398539543637254715371a62186216321a0216021a94061a587a390a3b7838573a27387a175a182a1a471a371a621a021a940
private theorem box27686_23_gram747_checked : box27686_23_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram745_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram747_run (by decide +kernel)

def box27686_23_gram745 : Tree 12 := .split 62 0x98b661a5a273a621862121309610321061a5a2734231a621602164502130321061a595748573a27382732173a07360727032647154715371a6217621a021602150212130321061a5a27352732173a073a6212130321061a5a27321734031a6212130321087a375a32173914387a175a1a471a3715371437197317031 1 10 (124533535333562) box27686_23_gram746 box27686_23_gram747
private theorem box27686_23_gram745_checked : box27686_23_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram745_run box27686_23_gram745_left_eq box27686_23_gram745_right_eq box27686_23_gram746_checked box27686_23_gram747_checked

def box27686_23_gram739 : Tree 12 := .split 9 0x615221303210a27352732173213032102173 1 7 (-60200440474821) box27686_23_gram740 box27686_23_gram745
theorem box27686_23_gram739_checked : box27686_23_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram738_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram739_run box27686_23_gram739_left_eq box27686_23_gram739_right_eq box27686_23_gram740_checked box27686_23_gram745_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
