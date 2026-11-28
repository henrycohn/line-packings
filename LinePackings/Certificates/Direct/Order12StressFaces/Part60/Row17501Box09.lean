module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17501_9_start : Option (Grid 12) := box17501_9_startRows.map Grid.ofRows
private theorem box17501_9_start_eq : (some (angleStart row17501Pattern row17501Cuts (207112806300908, 207482242207841))) = box17501_9_start := by decide +kernel

private def box17501_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382))).map Grid.toRows)
private def box17501_9_gram0_run0 : Option (Grid 12) := box17501_9_gram0_run0Rows.map Grid.ofRows
private theorem box17501_9_gram0_run0_eq : (box17501_9_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382)) = box17501_9_gram0_run0 := by decide +kernel

private theorem box17501_9_gram0_run : box17501_9_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382) = box17501_9_gram0_run0 :=
  box17501_9_gram0_run0_eq

private def box17501_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram0_run0 0 0 3 6 (-115399824534878) false).map Grid.toRows)
private def box17501_9_gram0_left : Option (Grid 12) := box17501_9_gram0_leftRows.map Grid.ofRows
private theorem box17501_9_gram0_left_eq : splitChild? row17501Orientation.signs box17501_9_gram0_run0 0 0 3 6 (-115399824534878) false = box17501_9_gram0_left := by decide +kernel

private def box17501_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram0_run0 0 0 3 6 (-115399824534878) true).map Grid.toRows)
private def box17501_9_gram0_right : Option (Grid 12) := box17501_9_gram0_rightRows.map Grid.ofRows
private theorem box17501_9_gram0_right_eq : splitChild? row17501Orientation.signs box17501_9_gram0_run0 0 0 3 6 (-115399824534878) true = box17501_9_gram0_right := by decide +kernel

private def box17501_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_9_gram1_run0 : Option (Grid 12) := box17501_9_gram1_run0Rows.map Grid.ofRows
private theorem box17501_9_gram1_run0_eq : (box17501_9_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_9_gram1_run0 := by decide +kernel

private theorem box17501_9_gram1_run : box17501_9_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_9_gram1_run0 :=
  box17501_9_gram1_run0_eq

private def box17501_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram1_run0 0 0 2 3 (78100499458383) false).map Grid.toRows)
private def box17501_9_gram1_left : Option (Grid 12) := box17501_9_gram1_leftRows.map Grid.ofRows
private theorem box17501_9_gram1_left_eq : splitChild? row17501Orientation.signs box17501_9_gram1_run0 0 0 2 3 (78100499458383) false = box17501_9_gram1_left := by decide +kernel

private def box17501_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram1_run0 0 0 2 3 (78100499458383) true).map Grid.toRows)
private def box17501_9_gram1_right : Option (Grid 12) := box17501_9_gram1_rightRows.map Grid.ofRows
private theorem box17501_9_gram1_right_eq : splitChild? row17501Orientation.signs box17501_9_gram1_run0 0 0 2 3 (78100499458383) true = box17501_9_gram1_right := by decide +kernel

private theorem box17501_9_gram2_run : box17501_9_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_9_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_9_gram1_left

private def box17501_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram1_left 0 0 3 6 (-161441033371360) false).map Grid.toRows)
private def box17501_9_gram2_left : Option (Grid 12) := box17501_9_gram2_leftRows.map Grid.ofRows
private theorem box17501_9_gram2_left_eq : splitChild? row17501Orientation.signs box17501_9_gram1_left 0 0 3 6 (-161441033371360) false = box17501_9_gram2_left := by decide +kernel

private def box17501_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram1_left 0 0 3 6 (-161441033371360) true).map Grid.toRows)
private def box17501_9_gram2_right : Option (Grid 12) := box17501_9_gram2_rightRows.map Grid.ofRows
private theorem box17501_9_gram2_right_eq : splitChild? row17501Orientation.signs box17501_9_gram1_left 0 0 3 6 (-161441033371360) true = box17501_9_gram2_right := by decide +kernel

private def box17501_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram2_left.bind (run row17501Orientation.signs 2 0x85969863))).map Grid.toRows)
private def box17501_9_gram3_run0 : Option (Grid 12) := box17501_9_gram3_run0Rows.map Grid.ofRows
private theorem box17501_9_gram3_run0_eq : (box17501_9_gram2_left.bind (run row17501Orientation.signs 2 0x85969863)) = box17501_9_gram3_run0 := by decide +kernel

private theorem box17501_9_gram3_run : box17501_9_gram2_left.bind (run row17501Orientation.signs 2 0x85969863) = box17501_9_gram3_run0 :=
  box17501_9_gram3_run0_eq

private def box17501_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram3_run0 0 0 2 3 (47052741117340) false).map Grid.toRows)
private def box17501_9_gram3_left : Option (Grid 12) := box17501_9_gram3_leftRows.map Grid.ofRows
private theorem box17501_9_gram3_left_eq : splitChild? row17501Orientation.signs box17501_9_gram3_run0 0 0 2 3 (47052741117340) false = box17501_9_gram3_left := by decide +kernel

private def box17501_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram3_run0 0 0 2 3 (47052741117340) true).map Grid.toRows)
private def box17501_9_gram3_right : Option (Grid 12) := box17501_9_gram3_rightRows.map Grid.ofRows
private theorem box17501_9_gram3_right_eq : splitChild? row17501Orientation.signs box17501_9_gram3_run0 0 0 2 3 (47052741117340) true = box17501_9_gram3_right := by decide +kernel

private def box17501_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram3_left.bind (run row17501Orientation.signs 6 0x918053626132803260322130))).map Grid.toRows)
private def box17501_9_gram4_run0 : Option (Grid 12) := box17501_9_gram4_run0Rows.map Grid.ofRows
private theorem box17501_9_gram4_run0_eq : (box17501_9_gram3_left.bind (run row17501Orientation.signs 6 0x918053626132803260322130)) = box17501_9_gram4_run0 := by decide +kernel

private theorem box17501_9_gram4_run : box17501_9_gram3_left.bind (run row17501Orientation.signs 6 0x918053626132803260322130) = box17501_9_gram4_run0 :=
  box17501_9_gram4_run0_eq

private def box17501_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram4_run0 0 0 3 6 (-184461637789601) false).map Grid.toRows)
private def box17501_9_gram4_left : Option (Grid 12) := box17501_9_gram4_leftRows.map Grid.ofRows
private theorem box17501_9_gram4_left_eq : splitChild? row17501Orientation.signs box17501_9_gram4_run0 0 0 3 6 (-184461637789601) false = box17501_9_gram4_left := by decide +kernel

private def box17501_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram4_run0 0 0 3 6 (-184461637789601) true).map Grid.toRows)
private def box17501_9_gram4_right : Option (Grid 12) := box17501_9_gram4_rightRows.map Grid.ofRows
private theorem box17501_9_gram4_right_eq : splitChild? row17501Orientation.signs box17501_9_gram4_run0 0 0 3 6 (-184461637789601) true = box17501_9_gram4_right := by decide +kernel

private def box17501_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_9_gram5_run0 : Option (Grid 12) := box17501_9_gram5_run0Rows.map Grid.ofRows
private theorem box17501_9_gram5_run0_eq : (box17501_9_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_9_gram5_run0 := by decide +kernel

private theorem box17501_9_gram5_run : box17501_9_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_9_gram5_run0 :=
  box17501_9_gram5_run0_eq

def box17501_9_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_9_gram5_checked : box17501_9_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_9_gram5_run (by decide +kernel)

private def box17501_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram4_right.bind (run row17501Orientation.signs 15 0xa0935386a395a375853243b6538673956193b68191608596538661939863))).map Grid.toRows)
private def box17501_9_gram6_run0 : Option (Grid 12) := box17501_9_gram6_run0Rows.map Grid.ofRows
private theorem box17501_9_gram6_run0_eq : (box17501_9_gram4_right.bind (run row17501Orientation.signs 15 0xa0935386a395a375853243b6538673956193b68191608596538661939863)) = box17501_9_gram6_run0 := by decide +kernel

private theorem box17501_9_gram6_run : box17501_9_gram4_right.bind (run row17501Orientation.signs 15 0xa0935386a395a375853243b6538673956193b68191608596538661939863) = box17501_9_gram6_run0 :=
  box17501_9_gram6_run0_eq

private def box17501_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram6_run0 0 0 2 3 (35185073989627) false).map Grid.toRows)
private def box17501_9_gram6_left : Option (Grid 12) := box17501_9_gram6_leftRows.map Grid.ofRows
private theorem box17501_9_gram6_left_eq : splitChild? row17501Orientation.signs box17501_9_gram6_run0 0 0 2 3 (35185073989627) false = box17501_9_gram6_left := by decide +kernel

private def box17501_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram6_run0 0 0 2 3 (35185073989627) true).map Grid.toRows)
private def box17501_9_gram6_right : Option (Grid 12) := box17501_9_gram6_rightRows.map Grid.ofRows
private theorem box17501_9_gram6_right_eq : splitChild? row17501Orientation.signs box17501_9_gram6_run0 0 0 2 3 (35185073989627) true = box17501_9_gram6_right := by decide +kernel

private def box17501_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram6_left.bind (run row17501Orientation.signs 32 0x97a57532a24373954253432142534321425343214253738287b143218765a6934253853276b1b68143217120a395425353628132713261327032603243212130))).map Grid.toRows)
private def box17501_9_gram7_run0 : Option (Grid 12) := box17501_9_gram7_run0Rows.map Grid.ofRows
private theorem box17501_9_gram7_run0_eq : (box17501_9_gram6_left.bind (run row17501Orientation.signs 32 0x97a57532a24373954253432142534321425343214253738287b143218765a6934253853276b1b68143217120a395425353628132713261327032603243212130)) = box17501_9_gram7_run0 := by decide +kernel

private theorem box17501_9_gram7_run : box17501_9_gram6_left.bind (run row17501Orientation.signs 32 0x97a57532a24373954253432142534321425343214253738287b143218765a6934253853276b1b68143217120a395425353628132713261327032603243212130) = box17501_9_gram7_run0 :=
  box17501_9_gram7_run0_eq

private def box17501_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram7_run0 0 0 3 6 (-172951335580481) false).map Grid.toRows)
private def box17501_9_gram7_left : Option (Grid 12) := box17501_9_gram7_leftRows.map Grid.ofRows
private theorem box17501_9_gram7_left_eq : splitChild? row17501Orientation.signs box17501_9_gram7_run0 0 0 3 6 (-172951335580481) false = box17501_9_gram7_left := by decide +kernel

private def box17501_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram7_run0 0 0 3 6 (-172951335580481) true).map Grid.toRows)
private def box17501_9_gram7_right : Option (Grid 12) := box17501_9_gram7_rightRows.map Grid.ofRows
private theorem box17501_9_gram7_right_eq : splitChild? row17501Orientation.signs box17501_9_gram7_run0 0 0 3 6 (-172951335580481) true = box17501_9_gram7_right := by decide +kernel

private def box17501_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram7_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_9_gram8_run0 : Option (Grid 12) := box17501_9_gram8_run0Rows.map Grid.ofRows
private theorem box17501_9_gram8_run0_eq : (box17501_9_gram7_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_9_gram8_run0 := by decide +kernel

private theorem box17501_9_gram8_run : box17501_9_gram7_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_9_gram8_run0 :=
  box17501_9_gram8_run0_eq

def box17501_9_gram8 : Tree 12 := .close 1 0x6130
private theorem box17501_9_gram8_checked : box17501_9_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17501_9_gram8_run (by decide +kernel)

private def box17501_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram7_right.bind (run row17501Orientation.signs 32 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a072853275328132613287b14031432171208296958697a573a5a39592832163a2534253a5437382ba4285327532813287b1b28182965386739581936193986392639163))).map Grid.toRows)
private def box17501_9_gram9_run0 : Option (Grid 12) := box17501_9_gram9_run0Rows.map Grid.ofRows
private theorem box17501_9_gram9_run0_eq : (box17501_9_gram7_right.bind (run row17501Orientation.signs 32 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a072853275328132613287b14031432171208296958697a573a5a39592832163a2534253a5437382ba4285327532813287b1b28182965386739581936193986392639163)) = box17501_9_gram9_run0 := by decide +kernel

private def box17501_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram9_run0.bind (run row17501Orientation.signs 32 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a0728532))).map Grid.toRows)
private def box17501_9_gram9_run32 : Option (Grid 12) := box17501_9_gram9_run32Rows.map Grid.ofRows
private theorem box17501_9_gram9_run32_eq : (box17501_9_gram9_run0.bind (run row17501Orientation.signs 32 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a0728532)) = box17501_9_gram9_run32 := by decide +kernel

private def box17501_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram9_run32.bind (run row17501Orientation.signs 12 0x43b2b382b342432142b821b8b2a7ba634253a243b382a672))).map Grid.toRows)
private def box17501_9_gram9_run64 : Option (Grid 12) := box17501_9_gram9_run64Rows.map Grid.ofRows
private theorem box17501_9_gram9_run64_eq : (box17501_9_gram9_run32.bind (run row17501Orientation.signs 12 0x43b2b382b342432142b821b8b2a7ba634253a243b382a672)) = box17501_9_gram9_run64 := by decide +kernel

private theorem box17501_9_gram9_run : box17501_9_gram7_right.bind (run row17501Orientation.signs 76 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a072853275328132613287b14031432171208296958697a573a5a39592832163a2534253a5437382ba4285327532813287b1b28182965386739581936193986392639163) = box17501_9_gram9_run64 :=
  run_from_eq row17501Orientation.signs 32 44 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a072853275328132613287b14031432171208296958697a573a5a39592832163a2534253a5437382ba4285327532813287b1b28182965386739581936193986392639163 box17501_9_gram9_run0_eq (run_from_eq row17501Orientation.signs 32 12 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a0728532 box17501_9_gram9_run32_eq (box17501_9_gram9_run64_eq))

def box17501_9_gram9 : Tree 12 := .close 76 0x43b2b382b342432142b821b8b2a7ba634253a243b382a6728432a690b2a78296a395b3a49283ba63a543a243b382a672b372a07276b1b681b2814321a690b2a79586a39573959753a2534253a543a243a0437382a072853275328132613287b14031432171208296958697a573a5a39592832163a2534253a5437382ba4285327532813287b1b28182965386739581936193986392639163
private theorem box17501_9_gram9_checked : box17501_9_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram9_run (by decide +kernel)

def box17501_9_gram7 : Tree 12 := .split 32 0x97a57532a24373954253432142534321425343214253738287b143218765a6934253853276b1b68143217120a395425353628132713261327032603243212130 3 6 (-172951335580481) box17501_9_gram8 box17501_9_gram9
private theorem box17501_9_gram7_checked : box17501_9_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram7_run box17501_9_gram7_left_eq box17501_9_gram7_right_eq box17501_9_gram8_checked box17501_9_gram9_checked

private def box17501_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram6_right.bind (run row17501Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box17501_9_gram10_run0 : Option (Grid 12) := box17501_9_gram10_run0Rows.map Grid.ofRows
private theorem box17501_9_gram10_run0_eq : (box17501_9_gram6_right.bind (run row17501Orientation.signs 2 0x61322130)) = box17501_9_gram10_run0 := by decide +kernel

private theorem box17501_9_gram10_run : box17501_9_gram6_right.bind (run row17501Orientation.signs 2 0x61322130) = box17501_9_gram10_run0 :=
  box17501_9_gram10_run0_eq

def box17501_9_gram10 : Tree 12 := .close 2 0x61322130
private theorem box17501_9_gram10_checked : box17501_9_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram10_run (by decide +kernel)

def box17501_9_gram6 : Tree 12 := .split 15 0xa0935386a395a375853243b6538673956193b68191608596538661939863 2 3 (35185073989627) box17501_9_gram7 box17501_9_gram10
private theorem box17501_9_gram6_checked : box17501_9_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_9_gram6_run box17501_9_gram6_left_eq box17501_9_gram6_right_eq box17501_9_gram7_checked box17501_9_gram10_checked

def box17501_9_gram4 : Tree 12 := .split 6 0x918053626132803260322130 3 6 (-184461637789601) box17501_9_gram5 box17501_9_gram6
private theorem box17501_9_gram4_checked : box17501_9_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram4_run box17501_9_gram4_left_eq box17501_9_gram4_right_eq box17501_9_gram5_checked box17501_9_gram6_checked

private def box17501_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_9_gram11_run0 : Option (Grid 12) := box17501_9_gram11_run0Rows.map Grid.ofRows
private theorem box17501_9_gram11_run0_eq : (box17501_9_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_9_gram11_run0 := by decide +kernel

private theorem box17501_9_gram11_run : box17501_9_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_9_gram11_run0 :=
  box17501_9_gram11_run0_eq

def box17501_9_gram11 : Tree 12 := .close 1 0x6032
private theorem box17501_9_gram11_checked : box17501_9_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram11_run (by decide +kernel)

def box17501_9_gram3 : Tree 12 := .split 2 0x85969863 2 3 (47052741117340) box17501_9_gram4 box17501_9_gram11
private theorem box17501_9_gram3_checked : box17501_9_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram3_run box17501_9_gram3_left_eq box17501_9_gram3_right_eq box17501_9_gram4_checked box17501_9_gram11_checked

private theorem box17501_9_gram12_run : box17501_9_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_9_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_9_gram2_right

private def box17501_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram2_right 0 0 2 3 (50708953160148) false).map Grid.toRows)
private def box17501_9_gram12_left : Option (Grid 12) := box17501_9_gram12_leftRows.map Grid.ofRows
private theorem box17501_9_gram12_left_eq : splitChild? row17501Orientation.signs box17501_9_gram2_right 0 0 2 3 (50708953160148) false = box17501_9_gram12_left := by decide +kernel

private def box17501_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram2_right 0 0 2 3 (50708953160148) true).map Grid.toRows)
private def box17501_9_gram12_right : Option (Grid 12) := box17501_9_gram12_rightRows.map Grid.ofRows
private theorem box17501_9_gram12_right_eq : splitChild? row17501Orientation.signs box17501_9_gram2_right 0 0 2 3 (50708953160148) true = box17501_9_gram12_right := by decide +kernel

private def box17501_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram12_left.bind (run row17501Orientation.signs 3 0x613280322130))).map Grid.toRows)
private def box17501_9_gram13_run0 : Option (Grid 12) := box17501_9_gram13_run0Rows.map Grid.ofRows
private theorem box17501_9_gram13_run0_eq : (box17501_9_gram12_left.bind (run row17501Orientation.signs 3 0x613280322130)) = box17501_9_gram13_run0 := by decide +kernel

private theorem box17501_9_gram13_run : box17501_9_gram12_left.bind (run row17501Orientation.signs 3 0x613280322130) = box17501_9_gram13_run0 :=
  box17501_9_gram13_run0_eq

private def box17501_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram13_run0 0 0 3 6 (-138420428953119) false).map Grid.toRows)
private def box17501_9_gram13_left : Option (Grid 12) := box17501_9_gram13_leftRows.map Grid.ofRows
private theorem box17501_9_gram13_left_eq : splitChild? row17501Orientation.signs box17501_9_gram13_run0 0 0 3 6 (-138420428953119) false = box17501_9_gram13_left := by decide +kernel

private def box17501_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram13_run0 0 0 3 6 (-138420428953119) true).map Grid.toRows)
private def box17501_9_gram13_right : Option (Grid 12) := box17501_9_gram13_rightRows.map Grid.ofRows
private theorem box17501_9_gram13_right_eq : splitChild? row17501Orientation.signs box17501_9_gram13_run0 0 0 3 6 (-138420428953119) true = box17501_9_gram13_right := by decide +kernel

private def box17501_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863))).map Grid.toRows)
private def box17501_9_gram14_run0 : Option (Grid 12) := box17501_9_gram14_run0Rows.map Grid.ofRows
private theorem box17501_9_gram14_run0_eq : (box17501_9_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863)) = box17501_9_gram14_run0 := by decide +kernel

private theorem box17501_9_gram14_run : box17501_9_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863) = box17501_9_gram14_run0 :=
  box17501_9_gram14_run0_eq

private def box17501_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram14_run0 0 0 2 3 (37013180011031) false).map Grid.toRows)
private def box17501_9_gram14_left : Option (Grid 12) := box17501_9_gram14_leftRows.map Grid.ofRows
private theorem box17501_9_gram14_left_eq : splitChild? row17501Orientation.signs box17501_9_gram14_run0 0 0 2 3 (37013180011031) false = box17501_9_gram14_left := by decide +kernel

private def box17501_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram14_run0 0 0 2 3 (37013180011031) true).map Grid.toRows)
private def box17501_9_gram14_right : Option (Grid 12) := box17501_9_gram14_rightRows.map Grid.ofRows
private theorem box17501_9_gram14_right_eq : splitChild? row17501Orientation.signs box17501_9_gram14_run0 0 0 2 3 (37013180011031) true = box17501_9_gram14_right := by decide +kernel

private def box17501_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram14_left.bind (run row17501Orientation.signs 21 0x538642534321425385324321538642538532432153868532b68143819180538653628132613280322130))).map Grid.toRows)
private def box17501_9_gram15_run0 : Option (Grid 12) := box17501_9_gram15_run0Rows.map Grid.ofRows
private theorem box17501_9_gram15_run0_eq : (box17501_9_gram14_left.bind (run row17501Orientation.signs 21 0x538642534321425385324321538642538532432153868532b68143819180538653628132613280322130)) = box17501_9_gram15_run0 := by decide +kernel

private theorem box17501_9_gram15_run : box17501_9_gram14_left.bind (run row17501Orientation.signs 21 0x538642534321425385324321538642538532432153868532b68143819180538653628132613280322130) = box17501_9_gram15_run0 :=
  box17501_9_gram15_run0_eq

private def box17501_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram15_run0 0 0 3 6 (-149930731162240) false).map Grid.toRows)
private def box17501_9_gram15_left : Option (Grid 12) := box17501_9_gram15_leftRows.map Grid.ofRows
private theorem box17501_9_gram15_left_eq : splitChild? row17501Orientation.signs box17501_9_gram15_run0 0 0 3 6 (-149930731162240) false = box17501_9_gram15_left := by decide +kernel

private def box17501_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram15_run0 0 0 3 6 (-149930731162240) true).map Grid.toRows)
private def box17501_9_gram15_right : Option (Grid 12) := box17501_9_gram15_rightRows.map Grid.ofRows
private theorem box17501_9_gram15_right_eq : splitChild? row17501Orientation.signs box17501_9_gram15_run0 0 0 3 6 (-149930731162240) true = box17501_9_gram15_right := by decide +kernel

private def box17501_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram15_left.bind (run row17501Orientation.signs 30 0xb9819130b2a78296ba42a243928390834253b2814321538673958532813280328296b9865386a39561938093928398639163425353626132a3414321))).map Grid.toRows)
private def box17501_9_gram16_run0 : Option (Grid 12) := box17501_9_gram16_run0Rows.map Grid.ofRows
private theorem box17501_9_gram16_run0_eq : (box17501_9_gram15_left.bind (run row17501Orientation.signs 30 0xb9819130b2a78296ba42a243928390834253b2814321538673958532813280328296b9865386a39561938093928398639163425353626132a3414321)) = box17501_9_gram16_run0 := by decide +kernel

private theorem box17501_9_gram16_run : box17501_9_gram15_left.bind (run row17501Orientation.signs 30 0xb9819130b2a78296ba42a243928390834253b2814321538673958532813280328296b9865386a39561938093928398639163425353626132a3414321) = box17501_9_gram16_run0 :=
  box17501_9_gram16_run0_eq

private def box17501_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram16_run0 0 0 2 3 (30165293436472) false).map Grid.toRows)
private def box17501_9_gram16_left : Option (Grid 12) := box17501_9_gram16_leftRows.map Grid.ofRows
private theorem box17501_9_gram16_left_eq : splitChild? row17501Orientation.signs box17501_9_gram16_run0 0 0 2 3 (30165293436472) false = box17501_9_gram16_left := by decide +kernel

private def box17501_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram16_run0 0 0 2 3 (30165293436472) true).map Grid.toRows)
private def box17501_9_gram16_right : Option (Grid 12) := box17501_9_gram16_rightRows.map Grid.ofRows
private theorem box17501_9_gram16_right_eq : splitChild? row17501Orientation.signs box17501_9_gram16_run0 0 0 2 3 (30165293436472) true = box17501_9_gram16_right := by decide +kernel

private def box17501_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram16_left.bind (run row17501Orientation.signs 22 0xa273a2437382a37287b1a395a543a2437382718287b17120a3958263425387b2536281327132703243212130))).map Grid.toRows)
private def box17501_9_gram17_run0 : Option (Grid 12) := box17501_9_gram17_run0Rows.map Grid.ofRows
private theorem box17501_9_gram17_run0_eq : (box17501_9_gram16_left.bind (run row17501Orientation.signs 22 0xa273a2437382a37287b1a395a543a2437382718287b17120a3958263425387b2536281327132703243212130)) = box17501_9_gram17_run0 := by decide +kernel

private theorem box17501_9_gram17_run : box17501_9_gram16_left.bind (run row17501Orientation.signs 22 0xa273a2437382a37287b1a395a543a2437382718287b17120a3958263425387b2536281327132703243212130) = box17501_9_gram17_run0 :=
  box17501_9_gram17_run0_eq

def box17501_9_gram17 : Tree 12 := .close 22 0xa273a2437382a37287b1a395a543a2437382718287b17120a3958263425387b2536281327132703243212130
private theorem box17501_9_gram17_checked : box17501_9_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box17501_9_gram17_run (by decide +kernel)

private def box17501_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram16_right.bind (run row17501Orientation.signs 30 0xb162b142b681b281826142b821b8b2a78296ba95b5848193928391634253b543a543a243b9729562536284326132b28192318421b321432182302130))).map Grid.toRows)
private def box17501_9_gram18_run0 : Option (Grid 12) := box17501_9_gram18_run0Rows.map Grid.ofRows
private theorem box17501_9_gram18_run0_eq : (box17501_9_gram16_right.bind (run row17501Orientation.signs 30 0xb162b142b681b281826142b821b8b2a78296ba95b5848193928391634253b543a543a243b9729562536284326132b28192318421b321432182302130)) = box17501_9_gram18_run0 := by decide +kernel

private theorem box17501_9_gram18_run : box17501_9_gram16_right.bind (run row17501Orientation.signs 30 0xb162b142b681b281826142b821b8b2a78296ba95b5848193928391634253b543a543a243b9729562536284326132b28192318421b321432182302130) = box17501_9_gram18_run0 :=
  box17501_9_gram18_run0_eq

def box17501_9_gram18 : Tree 12 := .close 30 0xb162b142b681b281826142b821b8b2a78296ba95b5848193928391634253b543a543a243b9729562536284326132b28192318421b321432182302130
private theorem box17501_9_gram18_checked : box17501_9_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram18_run (by decide +kernel)

def box17501_9_gram16 : Tree 12 := .split 30 0xb9819130b2a78296ba42a243928390834253b2814321538673958532813280328296b9865386a39561938093928398639163425353626132a3414321 2 3 (30165293436472) box17501_9_gram17 box17501_9_gram18
private theorem box17501_9_gram16_checked : box17501_9_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram16_run box17501_9_gram16_left_eq box17501_9_gram16_right_eq box17501_9_gram17_checked box17501_9_gram18_checked

private def box17501_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram15_right.bind (run row17501Orientation.signs 32 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42b53287b1b981b28191307120b28797a5a39590834253a24387b295628132713280327032b281432191808296b98673a5a3958093928390839863926392535362))).map Grid.toRows)
private def box17501_9_gram19_run0 : Option (Grid 12) := box17501_9_gram19_run0Rows.map Grid.ofRows
private theorem box17501_9_gram19_run0_eq : (box17501_9_gram15_right.bind (run row17501Orientation.signs 32 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42b53287b1b981b28191307120b28797a5a39590834253a24387b295628132713280327032b281432191808296b98673a5a3958093928390839863926392535362)) = box17501_9_gram19_run0 := by decide +kernel

private def box17501_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram19_run0.bind (run row17501Orientation.signs 18 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42))).map Grid.toRows)
private def box17501_9_gram19_run32 : Option (Grid 12) := box17501_9_gram19_run32Rows.map Grid.ofRows
private theorem box17501_9_gram19_run32_eq : (box17501_9_gram19_run0.bind (run row17501Orientation.signs 18 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42)) = box17501_9_gram19_run32 := by decide +kernel

private theorem box17501_9_gram19_run : box17501_9_gram15_right.bind (run row17501Orientation.signs 50 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42b53287b1b981b28191307120b28797a5a39590834253a24387b295628132713280327032b281432191808296b98673a5a3958093928390839863926392535362) = box17501_9_gram19_run32 :=
  run_from_eq row17501Orientation.signs 32 18 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42b53287b1b981b28191307120b28797a5a39590834253a24387b295628132713280327032b281432191808296b98673a5a3958093928390839863926392535362 box17501_9_gram19_run0_eq (box17501_9_gram19_run32_eq)

def box17501_9_gram19 : Tree 12 := .close 50 0xa273a243a3b273b243b2b3827382ba7287b1b321a2b7b2a7ba957395a2437182b972ba42b53287b1b981b28191307120b28797a5a39590834253a24387b295628132713280327032b281432191808296b98673a5a3958093928390839863926392535362
private theorem box17501_9_gram19_checked : box17501_9_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram19_run (by decide +kernel)

def box17501_9_gram15 : Tree 12 := .split 21 0x538642534321425385324321538642538532432153868532b68143819180538653628132613280322130 3 6 (-149930731162240) box17501_9_gram16 box17501_9_gram19
private theorem box17501_9_gram15_checked : box17501_9_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram15_run box17501_9_gram15_left_eq box17501_9_gram15_right_eq box17501_9_gram16_checked box17501_9_gram19_checked

private def box17501_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram14_right.bind (run row17501Orientation.signs 21 0xb982b972b28182b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130))).map Grid.toRows)
private def box17501_9_gram20_run0 : Option (Grid 12) := box17501_9_gram20_run0Rows.map Grid.ofRows
private theorem box17501_9_gram20_run0_eq : (box17501_9_gram14_right.bind (run row17501Orientation.signs 21 0xb982b972b28182b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130)) = box17501_9_gram20_run0 := by decide +kernel

private theorem box17501_9_gram20_run : box17501_9_gram14_right.bind (run row17501Orientation.signs 21 0xb982b972b28182b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130) = box17501_9_gram20_run0 :=
  box17501_9_gram20_run0_eq

def box17501_9_gram20 : Tree 12 := .close 21 0xb982b972b28182b7b29797a58792b9729562b981b2818261923181936193b983928391636132b3212130
private theorem box17501_9_gram20_checked : box17501_9_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram20_run (by decide +kernel)

def box17501_9_gram14 : Tree 12 := .split 4 0x6193918085969863 2 3 (37013180011031) box17501_9_gram15 box17501_9_gram20
private theorem box17501_9_gram14_checked : box17501_9_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram14_run box17501_9_gram14_left_eq box17501_9_gram14_right_eq box17501_9_gram15_checked box17501_9_gram20_checked

private def box17501_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram13_right.bind (run row17501Orientation.signs 7 0x5162538661939180859692839863))).map Grid.toRows)
private def box17501_9_gram21_run0 : Option (Grid 12) := box17501_9_gram21_run0Rows.map Grid.ofRows
private theorem box17501_9_gram21_run0_eq : (box17501_9_gram13_right.bind (run row17501Orientation.signs 7 0x5162538661939180859692839863)) = box17501_9_gram21_run0 := by decide +kernel

private theorem box17501_9_gram21_run : box17501_9_gram13_right.bind (run row17501Orientation.signs 7 0x5162538661939180859692839863) = box17501_9_gram21_run0 :=
  box17501_9_gram21_run0_eq

private def box17501_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram21_run0 0 0 2 3 (37013180011031) false).map Grid.toRows)
private def box17501_9_gram21_left : Option (Grid 12) := box17501_9_gram21_leftRows.map Grid.ofRows
private theorem box17501_9_gram21_left_eq : splitChild? row17501Orientation.signs box17501_9_gram21_run0 0 0 2 3 (37013180011031) false = box17501_9_gram21_left := by decide +kernel

private def box17501_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram21_run0 0 0 2 3 (37013180011031) true).map Grid.toRows)
private def box17501_9_gram21_right : Option (Grid 12) := box17501_9_gram21_rightRows.map Grid.ofRows
private theorem box17501_9_gram21_right_eq : splitChild? row17501Orientation.signs box17501_9_gram21_run0 0 0 2 3 (37013180011031) true = box17501_9_gram21_right := by decide +kernel

private def box17501_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram21_left.bind (run row17501Orientation.signs 32 0x9873738287b171a4a1827182a872743287b1a2b7425373827182ba4287b14321712082969283425387b271327032b28143217395a893a25381324381829673a5a3959263536281322130))).map Grid.toRows)
private def box17501_9_gram22_run0 : Option (Grid 12) := box17501_9_gram22_run0Rows.map Grid.ofRows
private theorem box17501_9_gram22_run0_eq : (box17501_9_gram21_left.bind (run row17501Orientation.signs 32 0x9873738287b171a4a1827182a872743287b1a2b7425373827182ba4287b14321712082969283425387b271327032b28143217395a893a25381324381829673a5a3959263536281322130)) = box17501_9_gram22_run0 := by decide +kernel

private def box17501_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram22_run0.bind (run row17501Orientation.signs 5 0x9873738287b171a4a182))).map Grid.toRows)
private def box17501_9_gram22_run32 : Option (Grid 12) := box17501_9_gram22_run32Rows.map Grid.ofRows
private theorem box17501_9_gram22_run32_eq : (box17501_9_gram22_run0.bind (run row17501Orientation.signs 5 0x9873738287b171a4a182)) = box17501_9_gram22_run32 := by decide +kernel

private theorem box17501_9_gram22_run : box17501_9_gram21_left.bind (run row17501Orientation.signs 37 0x9873738287b171a4a1827182a872743287b1a2b7425373827182ba4287b14321712082969283425387b271327032b28143217395a893a25381324381829673a5a3959263536281322130) = box17501_9_gram22_run32 :=
  run_from_eq row17501Orientation.signs 32 5 0x9873738287b171a4a1827182a872743287b1a2b7425373827182ba4287b14321712082969283425387b271327032b28143217395a893a25381324381829673a5a3959263536281322130 box17501_9_gram22_run0_eq (box17501_9_gram22_run32_eq)

def box17501_9_gram22 : Tree 12 := .close 37 0x9873738287b171a4a1827182a872743287b1a2b7425373827182ba4287b14321712082969283425387b271327032b28143217395a893a25381324381829673a5a3959263536281322130
private theorem box17501_9_gram22_checked : box17501_9_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box17501_9_gram22_run (by decide +kernel)

private def box17501_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram21_right.bind (run row17501Orientation.signs 32 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421b32143215320a2b7b287a39581939283916342535362ba42b281826153214321502153206120421081936193916387b2918251626132b2814031432150212130))).map Grid.toRows)
private def box17501_9_gram23_run0 : Option (Grid 12) := box17501_9_gram23_run0Rows.map Grid.ofRows
private theorem box17501_9_gram23_run0_eq : (box17501_9_gram21_right.bind (run row17501Orientation.signs 32 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421b32143215320a2b7b287a39581939283916342535362ba42b281826153214321502153206120421081936193916387b2918251626132b2814031432150212130)) = box17501_9_gram23_run0 := by decide +kernel

private def box17501_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram23_run0.bind (run row17501Orientation.signs 19 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421))).map Grid.toRows)
private def box17501_9_gram23_run32 : Option (Grid 12) := box17501_9_gram23_run32Rows.map Grid.ofRows
private theorem box17501_9_gram23_run32_eq : (box17501_9_gram23_run0.bind (run row17501Orientation.signs 19 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421)) = box17501_9_gram23_run32 := by decide +kernel

private theorem box17501_9_gram23_run : box17501_9_gram21_right.bind (run row17501Orientation.signs 51 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421b32143215320a2b7b287a39581939283916342535362ba42b281826153214321502153206120421081936193916387b2918251626132b2814031432150212130) = box17501_9_gram23_run32 :=
  run_from_eq row17501Orientation.signs 32 19 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421b32143215320a2b7b287a39581939283916342535362ba42b281826153214321502153206120421081936193916387b2918251626132b2814031432150212130 box17501_9_gram23_run0_eq (box17501_9_gram23_run32_eq)

def box17501_9_gram23 : Tree 12 := .close 51 0xa432a241a321a2b7ba95a395b564b9834253a143b9726452b342a342b681b281826192316421b32143215320a2b7b287a39581939283916342535362ba42b281826153214321502153206120421081936193916387b2918251626132b2814031432150212130
private theorem box17501_9_gram23_checked : box17501_9_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram23_run (by decide +kernel)

def box17501_9_gram21 : Tree 12 := .split 7 0x5162538661939180859692839863 2 3 (37013180011031) box17501_9_gram22 box17501_9_gram23
private theorem box17501_9_gram21_checked : box17501_9_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box17501_9_gram21_run box17501_9_gram21_left_eq box17501_9_gram21_right_eq box17501_9_gram22_checked box17501_9_gram23_checked

def box17501_9_gram13 : Tree 12 := .split 3 0x613280322130 3 6 (-138420428953119) box17501_9_gram14 box17501_9_gram21
private theorem box17501_9_gram13_checked : box17501_9_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram13_run box17501_9_gram13_left_eq box17501_9_gram13_right_eq box17501_9_gram14_checked box17501_9_gram21_checked

private def box17501_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_9_gram24_run0 : Option (Grid 12) := box17501_9_gram24_run0Rows.map Grid.ofRows
private theorem box17501_9_gram24_run0_eq : (box17501_9_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_9_gram24_run0 := by decide +kernel

private theorem box17501_9_gram24_run : box17501_9_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_9_gram24_run0 :=
  box17501_9_gram24_run0_eq

def box17501_9_gram24 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_9_gram24_checked : box17501_9_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram24_run (by decide +kernel)

def box17501_9_gram12 : Tree 12 := .split 0 0x0 2 3 (50708953160148) box17501_9_gram13 box17501_9_gram24
private theorem box17501_9_gram12_checked : box17501_9_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_9_gram12_run box17501_9_gram12_left_eq box17501_9_gram12_right_eq box17501_9_gram13_checked box17501_9_gram24_checked

def box17501_9_gram2 : Tree 12 := .split 0 0x0 3 6 (-161441033371360) box17501_9_gram3 box17501_9_gram12
private theorem box17501_9_gram2_checked : box17501_9_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram2_run box17501_9_gram2_left_eq box17501_9_gram2_right_eq box17501_9_gram3_checked box17501_9_gram12_checked

private def box17501_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_9_gram25_run0 : Option (Grid 12) := box17501_9_gram25_run0Rows.map Grid.ofRows
private theorem box17501_9_gram25_run0_eq : (box17501_9_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_9_gram25_run0 := by decide +kernel

private theorem box17501_9_gram25_run : box17501_9_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_9_gram25_run0 :=
  box17501_9_gram25_run0_eq

def box17501_9_gram25 : Tree 12 := .close 3 0x324143212130
private theorem box17501_9_gram25_checked : box17501_9_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram25_run (by decide +kernel)

def box17501_9_gram1 : Tree 12 := .split 1 0x3260 2 3 (78100499458383) box17501_9_gram2 box17501_9_gram25
private theorem box17501_9_gram1_checked : box17501_9_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram1_run box17501_9_gram1_left_eq box17501_9_gram1_right_eq box17501_9_gram2_checked box17501_9_gram25_checked

private def box17501_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram0_right.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_9_gram26_run0 : Option (Grid 12) := box17501_9_gram26_run0Rows.map Grid.ofRows
private theorem box17501_9_gram26_run0_eq : (box17501_9_gram0_right.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_9_gram26_run0 := by decide +kernel

private theorem box17501_9_gram26_run : box17501_9_gram0_right.bind (run row17501Orientation.signs 2 0x80969863) = box17501_9_gram26_run0 :=
  box17501_9_gram26_run0_eq

private def box17501_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram26_run0 0 0 2 3 (82122047508234) false).map Grid.toRows)
private def box17501_9_gram26_left : Option (Grid 12) := box17501_9_gram26_leftRows.map Grid.ofRows
private theorem box17501_9_gram26_left_eq : splitChild? row17501Orientation.signs box17501_9_gram26_run0 0 0 2 3 (82122047508234) false = box17501_9_gram26_left := by decide +kernel

private def box17501_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram26_run0 0 0 2 3 (82122047508234) true).map Grid.toRows)
private def box17501_9_gram26_right : Option (Grid 12) := box17501_9_gram26_rightRows.map Grid.ofRows
private theorem box17501_9_gram26_right_eq : splitChild? row17501Orientation.signs box17501_9_gram26_run0 0 0 2 3 (82122047508234) true = box17501_9_gram26_right := by decide +kernel

private def box17501_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram26_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_9_gram27_run0 : Option (Grid 12) := box17501_9_gram27_run0Rows.map Grid.ofRows
private theorem box17501_9_gram27_run0_eq : (box17501_9_gram26_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_9_gram27_run0 := by decide +kernel

private theorem box17501_9_gram27_run : box17501_9_gram26_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_9_gram27_run0 :=
  box17501_9_gram27_run0_eq

private def box17501_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram27_run0 0 0 3 6 (-69358615698396) false).map Grid.toRows)
private def box17501_9_gram27_left : Option (Grid 12) := box17501_9_gram27_leftRows.map Grid.ofRows
private theorem box17501_9_gram27_left_eq : splitChild? row17501Orientation.signs box17501_9_gram27_run0 0 0 3 6 (-69358615698396) false = box17501_9_gram27_left := by decide +kernel

private def box17501_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram27_run0 0 0 3 6 (-69358615698396) true).map Grid.toRows)
private def box17501_9_gram27_right : Option (Grid 12) := box17501_9_gram27_rightRows.map Grid.ofRows
private theorem box17501_9_gram27_right_eq : splitChild? row17501Orientation.signs box17501_9_gram27_run0 0 0 3 6 (-69358615698396) true = box17501_9_gram27_right := by decide +kernel

private theorem box17501_9_gram28_run : box17501_9_gram27_left.bind (run row17501Orientation.signs 0 0x0) = box17501_9_gram27_left :=
  run_from_zero row17501Orientation.signs 0 box17501_9_gram27_left

private def box17501_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram27_left 0 0 2 3 (52719727185074) false).map Grid.toRows)
private def box17501_9_gram28_left : Option (Grid 12) := box17501_9_gram28_leftRows.map Grid.ofRows
private theorem box17501_9_gram28_left_eq : splitChild? row17501Orientation.signs box17501_9_gram27_left 0 0 2 3 (52719727185074) false = box17501_9_gram28_left := by decide +kernel

private def box17501_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram27_left 0 0 2 3 (52719727185074) true).map Grid.toRows)
private def box17501_9_gram28_right : Option (Grid 12) := box17501_9_gram28_rightRows.map Grid.ofRows
private theorem box17501_9_gram28_right_eq : splitChild? row17501Orientation.signs box17501_9_gram27_left 0 0 2 3 (52719727185074) true = box17501_9_gram28_right := by decide +kernel

private def box17501_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram28_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_9_gram29_run0 : Option (Grid 12) := box17501_9_gram29_run0Rows.map Grid.ofRows
private theorem box17501_9_gram29_run0_eq : (box17501_9_gram28_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_9_gram29_run0 := by decide +kernel

private theorem box17501_9_gram29_run : box17501_9_gram28_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_9_gram29_run0 :=
  box17501_9_gram29_run0_eq

private def box17501_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram29_run0 0 0 3 6 (-92379220116637) false).map Grid.toRows)
private def box17501_9_gram29_left : Option (Grid 12) := box17501_9_gram29_leftRows.map Grid.ofRows
private theorem box17501_9_gram29_left_eq : splitChild? row17501Orientation.signs box17501_9_gram29_run0 0 0 3 6 (-92379220116637) false = box17501_9_gram29_left := by decide +kernel

private def box17501_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram29_run0 0 0 3 6 (-92379220116637) true).map Grid.toRows)
private def box17501_9_gram29_right : Option (Grid 12) := box17501_9_gram29_rightRows.map Grid.ofRows
private theorem box17501_9_gram29_right_eq : splitChild? row17501Orientation.signs box17501_9_gram29_run0 0 0 3 6 (-92379220116637) true = box17501_9_gram29_right := by decide +kernel

private def box17501_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram29_left.bind (run row17501Orientation.signs 24 0x809661939083918080969083809690834381809653869083809690838132829680969283908380328296809692839863))).map Grid.toRows)
private def box17501_9_gram30_run0 : Option (Grid 12) := box17501_9_gram30_run0Rows.map Grid.ofRows
private theorem box17501_9_gram30_run0_eq : (box17501_9_gram29_left.bind (run row17501Orientation.signs 24 0x809661939083918080969083809690834381809653869083809690838132829680969283908380328296809692839863)) = box17501_9_gram30_run0 := by decide +kernel

private theorem box17501_9_gram30_run : box17501_9_gram29_left.bind (run row17501Orientation.signs 24 0x809661939083918080969083809690834381809653869083809690838132829680969283908380328296809692839863) = box17501_9_gram30_run0 :=
  box17501_9_gram30_run0_eq

private def box17501_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram30_run0 0 0 2 3 (38018567023494) false).map Grid.toRows)
private def box17501_9_gram30_left : Option (Grid 12) := box17501_9_gram30_leftRows.map Grid.ofRows
private theorem box17501_9_gram30_left_eq : splitChild? row17501Orientation.signs box17501_9_gram30_run0 0 0 2 3 (38018567023494) false = box17501_9_gram30_left := by decide +kernel

private def box17501_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_9_gram30_run0 0 0 2 3 (38018567023494) true).map Grid.toRows)
private def box17501_9_gram30_right : Option (Grid 12) := box17501_9_gram30_rightRows.map Grid.ofRows
private theorem box17501_9_gram30_right_eq : splitChild? row17501Orientation.signs box17501_9_gram30_run0 0 0 2 3 (38018567023494) true = box17501_9_gram30_right := by decide +kernel

private def box17501_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram30_left.bind (run row17501Orientation.signs 25 0x60525042406160316130426561546452605264325031432142535132432150212160613053625162613242b1b28121305320))).map Grid.toRows)
private def box17501_9_gram31_run0 : Option (Grid 12) := box17501_9_gram31_run0Rows.map Grid.ofRows
private theorem box17501_9_gram31_run0_eq : (box17501_9_gram30_left.bind (run row17501Orientation.signs 25 0x60525042406160316130426561546452605264325031432142535132432150212160613053625162613242b1b28121305320)) = box17501_9_gram31_run0 := by decide +kernel

private theorem box17501_9_gram31_run : box17501_9_gram30_left.bind (run row17501Orientation.signs 25 0x60525042406160316130426561546452605264325031432142535132432150212160613053625162613242b1b28121305320) = box17501_9_gram31_run0 :=
  box17501_9_gram31_run0_eq

def box17501_9_gram31 : Tree 12 := .close 25 0x60525042406160316130426561546452605264325031432142535132432150212160613053625162613242b1b28121305320
private theorem box17501_9_gram31_checked : box17501_9_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box17501_9_gram31_run (by decide +kernel)

private def box17501_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram30_right.bind (run row17501Orientation.signs 4 0x6083806380328230))).map Grid.toRows)
private def box17501_9_gram32_run0 : Option (Grid 12) := box17501_9_gram32_run0Rows.map Grid.ofRows
private theorem box17501_9_gram32_run0_eq : (box17501_9_gram30_right.bind (run row17501Orientation.signs 4 0x6083806380328230)) = box17501_9_gram32_run0 := by decide +kernel

private theorem box17501_9_gram32_run : box17501_9_gram30_right.bind (run row17501Orientation.signs 4 0x6083806380328230) = box17501_9_gram32_run0 :=
  box17501_9_gram32_run0_eq

def box17501_9_gram32 : Tree 12 := .close 4 0x6083806380328230
private theorem box17501_9_gram32_checked : box17501_9_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram32_run (by decide +kernel)

def box17501_9_gram30 : Tree 12 := .split 24 0x809661939083918080969083809690834381809653869083809690838132829680969283908380328296809692839863 2 3 (38018567023494) box17501_9_gram31 box17501_9_gram32
private theorem box17501_9_gram30_checked : box17501_9_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram30_run box17501_9_gram30_left_eq box17501_9_gram30_right_eq box17501_9_gram31_checked box17501_9_gram32_checked

private def box17501_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_9_gram33_run0 : Option (Grid 12) := box17501_9_gram33_run0Rows.map Grid.ofRows
private theorem box17501_9_gram33_run0_eq : (box17501_9_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_9_gram33_run0 := by decide +kernel

private theorem box17501_9_gram33_run : box17501_9_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_9_gram33_run0 :=
  box17501_9_gram33_run0_eq

def box17501_9_gram33 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_9_gram33_checked : box17501_9_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram33_run (by decide +kernel)

def box17501_9_gram29 : Tree 12 := .split 1 0x2130 3 6 (-92379220116637) box17501_9_gram30 box17501_9_gram33
private theorem box17501_9_gram29_checked : box17501_9_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram29_run box17501_9_gram29_left_eq box17501_9_gram29_right_eq box17501_9_gram30_checked box17501_9_gram33_checked

private def box17501_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_9_gram34_run0 : Option (Grid 12) := box17501_9_gram34_run0Rows.map Grid.ofRows
private theorem box17501_9_gram34_run0_eq : (box17501_9_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_9_gram34_run0 := by decide +kernel

private theorem box17501_9_gram34_run : box17501_9_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_9_gram34_run0 :=
  box17501_9_gram34_run0_eq

def box17501_9_gram34 : Tree 12 := .close 3 0x324143212130
private theorem box17501_9_gram34_checked : box17501_9_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram34_run (by decide +kernel)

def box17501_9_gram28 : Tree 12 := .split 0 0x0 2 3 (52719727185074) box17501_9_gram29 box17501_9_gram34
private theorem box17501_9_gram28_checked : box17501_9_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram28_run box17501_9_gram28_left_eq box17501_9_gram28_right_eq box17501_9_gram29_checked box17501_9_gram34_checked

private def box17501_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram27_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_9_gram35_run0 : Option (Grid 12) := box17501_9_gram35_run0Rows.map Grid.ofRows
private theorem box17501_9_gram35_run0_eq : (box17501_9_gram27_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_9_gram35_run0 := by decide +kernel

private theorem box17501_9_gram35_run : box17501_9_gram27_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_9_gram35_run0 :=
  box17501_9_gram35_run0_eq

def box17501_9_gram35 : Tree 12 := .close 3 0x603161306183
private theorem box17501_9_gram35_checked : box17501_9_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram35_run (by decide +kernel)

def box17501_9_gram27 : Tree 12 := .split 2 0x61202130 3 6 (-69358615698396) box17501_9_gram28 box17501_9_gram35
private theorem box17501_9_gram27_checked : box17501_9_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box17501_9_gram27_run box17501_9_gram27_left_eq box17501_9_gram27_right_eq box17501_9_gram28_checked box17501_9_gram35_checked

private def box17501_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_9_gram26_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_9_gram36_run0 : Option (Grid 12) := box17501_9_gram36_run0Rows.map Grid.ofRows
private theorem box17501_9_gram36_run0_eq : (box17501_9_gram26_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_9_gram36_run0 := by decide +kernel

private theorem box17501_9_gram36_run : box17501_9_gram26_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_9_gram36_run0 :=
  box17501_9_gram36_run0_eq

def box17501_9_gram36 : Tree 12 := .close 1 0x8230
private theorem box17501_9_gram36_checked : box17501_9_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box17501_9_gram36_run (by decide +kernel)

def box17501_9_gram26 : Tree 12 := .split 2 0x80969863 2 3 (82122047508234) box17501_9_gram27 box17501_9_gram36
private theorem box17501_9_gram26_checked : box17501_9_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_9_gram26_run box17501_9_gram26_left_eq box17501_9_gram26_right_eq box17501_9_gram27_checked box17501_9_gram36_checked

def box17501_9_gram0 : Tree 12 := .split 7 0xb2874265438197a5649584b27382 3 6 (-115399824534878) box17501_9_gram1 box17501_9_gram26
private theorem box17501_9_gram0_checked : box17501_9_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_9_start = true :=
  Tree.checkToFrom_split_eq box17501_9_gram0_run box17501_9_gram0_left_eq box17501_9_gram0_right_eq box17501_9_gram1_checked box17501_9_gram26_checked

def box17501_9 : CoherenceTree 12 := .box box17501_9_gram0

theorem box17501_9_checked : box17501_9.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17501_9_gram0)
    box17501_9_start_eq box17501_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
