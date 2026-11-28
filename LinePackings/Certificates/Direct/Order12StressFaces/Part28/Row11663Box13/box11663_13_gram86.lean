module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram85_left.bind (run row11663Orientation.signs 2 0x60b3b130))).map Grid.toRows)
private def box11663_13_gram86_run0 : Option (Grid 12) := box11663_13_gram86_run0Rows.map Grid.ofRows
private theorem box11663_13_gram86_run0_eq : (box11663_13_gram85_left.bind (run row11663Orientation.signs 2 0x60b3b130)) = box11663_13_gram86_run0 := by decide +kernel

private theorem box11663_13_gram86_run : box11663_13_gram85_left.bind (run row11663Orientation.signs 2 0x60b3b130) = box11663_13_gram86_run0 :=
  box11663_13_gram86_run0_eq

private def box11663_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram86_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram86_left : Option (Grid 12) := box11663_13_gram86_leftRows.map Grid.ofRows
private theorem box11663_13_gram86_left_eq : splitChild? row11663Orientation.signs box11663_13_gram86_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram86_left := by decide +kernel

private def box11663_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram86_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram86_right : Option (Grid 12) := box11663_13_gram86_rightRows.map Grid.ofRows
private theorem box11663_13_gram86_right_eq : splitChild? row11663Orientation.signs box11663_13_gram86_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram86_right := by decide +kernel

private def box11663_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram86_left.bind (run row11663Orientation.signs 23 0x6198913090b880b69183603232b0b260813060b880b6603232b0b26096b8a3b893b860b880b681b3b263603232b0))).map Grid.toRows)
private def box11663_13_gram87_run0 : Option (Grid 12) := box11663_13_gram87_run0Rows.map Grid.ofRows
private theorem box11663_13_gram87_run0_eq : (box11663_13_gram86_left.bind (run row11663Orientation.signs 23 0x6198913090b880b69183603232b0b260813060b880b6603232b0b26096b8a3b893b860b880b681b3b263603232b0)) = box11663_13_gram87_run0 := by decide +kernel

private theorem box11663_13_gram87_run : box11663_13_gram86_left.bind (run row11663Orientation.signs 23 0x6198913090b880b69183603232b0b260813060b880b6603232b0b26096b8a3b893b860b880b681b3b263603232b0) = box11663_13_gram87_run0 :=
  box11663_13_gram87_run0_eq

private def box11663_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram87_run0 0 0 0 11 (122764531558879) false).map Grid.toRows)
private def box11663_13_gram87_left : Option (Grid 12) := box11663_13_gram87_leftRows.map Grid.ofRows
private theorem box11663_13_gram87_left_eq : splitChild? row11663Orientation.signs box11663_13_gram87_run0 0 0 0 11 (122764531558879) false = box11663_13_gram87_left := by decide +kernel

private def box11663_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram87_run0 0 0 0 11 (122764531558879) true).map Grid.toRows)
private def box11663_13_gram87_right : Option (Grid 12) := box11663_13_gram87_rightRows.map Grid.ofRows
private theorem box11663_13_gram87_right_eq : splitChild? row11663Orientation.signs box11663_13_gram87_run0 0 0 0 11 (122764531558879) true = box11663_13_gram87_right := by decide +kernel

private def box11663_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram87_left.bind (run row11663Orientation.signs 11 0x41b991b8b498b481843181b991b891b681b361b3b130))).map Grid.toRows)
private def box11663_13_gram88_run0 : Option (Grid 12) := box11663_13_gram88_run0Rows.map Grid.ofRows
private theorem box11663_13_gram88_run0_eq : (box11663_13_gram87_left.bind (run row11663Orientation.signs 11 0x41b991b8b498b481843181b991b891b681b361b3b130)) = box11663_13_gram88_run0 := by decide +kernel

private theorem box11663_13_gram88_run : box11663_13_gram87_left.bind (run row11663Orientation.signs 11 0x41b991b8b498b481843181b991b891b681b361b3b130) = box11663_13_gram88_run0 :=
  box11663_13_gram88_run0_eq

def box11663_13_gram88 : Tree 12 := .close 11 0x41b991b8b498b481843181b991b891b681b361b3b130
private theorem box11663_13_gram88_checked : box11663_13_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram88_run (by decide +kernel)

private def box11663_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram87_right.bind (run row11663Orientation.signs 32 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b28642939081934184319231823140319321432193802130321081b991b890b8b19892b680b642a54293a2832183813260324391932182b032b0b280213091b892b682b691b6b28661b382b032b0b260b230b130))).map Grid.toRows)
private def box11663_13_gram89_run0 : Option (Grid 12) := box11663_13_gram89_run0Rows.map Grid.ofRows
private theorem box11663_13_gram89_run0_eq : (box11663_13_gram87_right.bind (run row11663Orientation.signs 32 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b28642939081934184319231823140319321432193802130321081b991b890b8b19892b680b642a54293a2832183813260324391932182b032b0b280213091b892b682b691b6b28661b382b032b0b260b230b130)) = box11663_13_gram89_run0 := by decide +kernel

private def box11663_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram89_run0.bind (run row11663Orientation.signs 26 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b286429390819341843192318231403193214321))).map Grid.toRows)
private def box11663_13_gram89_run32 : Option (Grid 12) := box11663_13_gram89_run32Rows.map Grid.ofRows
private theorem box11663_13_gram89_run32_eq : (box11663_13_gram89_run0.bind (run row11663Orientation.signs 26 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b286429390819341843192318231403193214321)) = box11663_13_gram89_run32 := by decide +kernel

private theorem box11663_13_gram89_run : box11663_13_gram87_right.bind (run row11663Orientation.signs 58 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b28642939081934184319231823140319321432193802130321081b991b890b8b19892b680b642a54293a2832183813260324391932182b032b0b280213091b892b682b691b6b28661b382b032b0b260b230b130) = box11663_13_gram89_run32 :=
  run_from_eq row11663Orientation.signs 32 26 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b28642939081934184319231823140319321432193802130321081b991b890b8b19892b680b642a54293a2832183813260324391932182b032b0b280213091b892b682b691b6b28661b382b032b0b260b230b130 box11663_13_gram89_run0_eq (box11663_13_gram89_run32_eq)

def box11663_13_gram89 : Tree 12 := .close 58 0x40b3b49393b2b39292413241403193212130b42043104210321091b8409892b6b28642939081934184319231823140319321432193802130321081b991b890b8b19892b680b642a54293a2832183813260324391932182b032b0b280213091b892b682b691b6b28661b382b032b0b260b230b130
private theorem box11663_13_gram89_checked : box11663_13_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram89_run (by decide +kernel)

def box11663_13_gram87 : Tree 12 := .split 23 0x6198913090b880b69183603232b0b260813060b880b6603232b0b26096b8a3b893b860b880b681b3b263603232b0 0 11 (122764531558879) box11663_13_gram88 box11663_13_gram89
private theorem box11663_13_gram87_checked : box11663_13_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram87_run box11663_13_gram87_left_eq box11663_13_gram87_right_eq box11663_13_gram88_checked box11663_13_gram89_checked

private def box11663_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram86_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8))).map Grid.toRows)
private def box11663_13_gram90_run0 : Option (Grid 12) := box11663_13_gram90_run0Rows.map Grid.ofRows
private theorem box11663_13_gram90_run0_eq : (box11663_13_gram86_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8)) = box11663_13_gram90_run0 := by decide +kernel

private theorem box11663_13_gram90_run : box11663_13_gram86_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8) = box11663_13_gram90_run0 :=
  box11663_13_gram90_run0_eq

private def box11663_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram90_run0 0 0 0 11 (122764531558879) false).map Grid.toRows)
private def box11663_13_gram90_left : Option (Grid 12) := box11663_13_gram90_leftRows.map Grid.ofRows
private theorem box11663_13_gram90_left_eq : splitChild? row11663Orientation.signs box11663_13_gram90_run0 0 0 0 11 (122764531558879) false = box11663_13_gram90_left := by decide +kernel

private def box11663_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram90_run0 0 0 0 11 (122764531558879) true).map Grid.toRows)
private def box11663_13_gram90_right : Option (Grid 12) := box11663_13_gram90_rightRows.map Grid.ofRows
private theorem box11663_13_gram90_right_eq : splitChild? row11663Orientation.signs box11663_13_gram90_run0 0 0 0 11 (122764531558879) true = box11663_13_gram90_right := by decide +kernel

private def box11663_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram90_left.bind (run row11663Orientation.signs 19 0xb28682b0b28682b0b28682b0b28682b0b28682b0b263619832b091b0b26090b860b881b3b130))).map Grid.toRows)
private def box11663_13_gram91_run0 : Option (Grid 12) := box11663_13_gram91_run0Rows.map Grid.ofRows
private theorem box11663_13_gram91_run0_eq : (box11663_13_gram90_left.bind (run row11663Orientation.signs 19 0xb28682b0b28682b0b28682b0b28682b0b28682b0b263619832b091b0b26090b860b881b3b130)) = box11663_13_gram91_run0 := by decide +kernel

private theorem box11663_13_gram91_run : box11663_13_gram90_left.bind (run row11663Orientation.signs 19 0xb28682b0b28682b0b28682b0b28682b0b28682b0b263619832b091b0b26090b860b881b3b130) = box11663_13_gram91_run0 :=
  box11663_13_gram91_run0_eq

private def box11663_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram91_run0 0 0 3 11 (84331571393966) false).map Grid.toRows)
private def box11663_13_gram91_left : Option (Grid 12) := box11663_13_gram91_leftRows.map Grid.ofRows
private theorem box11663_13_gram91_left_eq : splitChild? row11663Orientation.signs box11663_13_gram91_run0 0 0 3 11 (84331571393966) false = box11663_13_gram91_left := by decide +kernel

private def box11663_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram91_run0 0 0 3 11 (84331571393966) true).map Grid.toRows)
private def box11663_13_gram91_right : Option (Grid 12) := box11663_13_gram91_rightRows.map Grid.ofRows
private theorem box11663_13_gram91_right_eq : splitChild? row11663Orientation.signs box11663_13_gram91_run0 0 0 3 11 (84331571393966) true = box11663_13_gram91_right := by decide +kernel

private def box11663_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram91_left.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b0213021b992b642a54293a273b2639132603243919231932132b0213093b692b691b672b361b3a073b263613232b07230213063b882b661b370b3b26332b0b230b130))).map Grid.toRows)
private def box11663_13_gram92_run0 : Option (Grid 12) := box11663_13_gram92_run0Rows.map Grid.ofRows
private theorem box11663_13_gram92_run0_eq : (box11663_13_gram91_left.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b0213021b992b642a54293a273b2639132603243919231932132b0213093b692b691b672b361b3a073b263613232b07230213063b882b661b370b3b26332b0b230b130)) = box11663_13_gram92_run0 := by decide +kernel

private def box11663_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram92_run0.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b02130))).map Grid.toRows)
private def box11663_13_gram92_run32 : Option (Grid 12) := box11663_13_gram92_run32Rows.map Grid.ofRows
private theorem box11663_13_gram92_run32_eq : (box11663_13_gram92_run0.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b02130)) = box11663_13_gram92_run32 := by decide +kernel

private def box11663_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram92_run32.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b3))).map Grid.toRows)
private def box11663_13_gram92_run64 : Option (Grid 12) := box11663_13_gram92_run64Rows.map Grid.ofRows
private theorem box11663_13_gram92_run64_eq : (box11663_13_gram92_run32.bind (run row11663Orientation.signs 32 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b3)) = box11663_13_gram92_run64 := by decide +kernel

private def box11663_13_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram92_run64.bind (run row11663Orientation.signs 6 0x92b3b293b263924393b24361))).map Grid.toRows)
private def box11663_13_gram92_run96 : Option (Grid 12) := box11663_13_gram92_run96Rows.map Grid.ofRows
private theorem box11663_13_gram92_run96_eq : (box11663_13_gram92_run64.bind (run row11663Orientation.signs 6 0x92b3b293b263924393b24361)) = box11663_13_gram92_run96 := by decide +kernel

private theorem box11663_13_gram92_run : box11663_13_gram91_left.bind (run row11663Orientation.signs 102 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b0213021b992b642a54293a273b2639132603243919231932132b0213093b692b691b672b361b3a073b263613232b07230213063b882b661b370b3b26332b0b230b130) = box11663_13_gram92_run96 :=
  run_from_eq row11663Orientation.signs 32 70 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b0213021b992b642a54293a273b2639132603243919231932132b0213093b692b691b672b361b3a073b263613232b07230213063b882b661b370b3b26332b0b230b130 box11663_13_gram92_run0_eq (run_from_eq row11663Orientation.signs 32 38 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b02130 box11663_13_gram92_run32_eq (run_from_eq row11663Orientation.signs 32 6 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b3 box11663_13_gram92_run64_eq (box11663_13_gram92_run96_eq)))

def box11663_13_gram92 : Tree 12 := .close 102 0x92b3b293b263924393b24361b261326193216321213061b921b9619842a592b3a273b2639243814393b2643291328132613292319321432132b0a4902130421084b964b921b990b692b372b342934093b26393b2a092603290419231403193214321402132b0b4302130421021b9609892b690b680b642934093b26391329231903140319321432132b0213021b992b642a54293a273b2639132603243919231932132b0213093b692b691b672b361b3a073b263613232b07230213063b882b661b370b3b26332b0b230b130
private theorem box11663_13_gram92_checked : box11663_13_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram92_run (by decide +kernel)

private def box11663_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram91_right.bind (run row11663Orientation.signs 11 0xb28682b091b6b28682b0619891b681b361b3b263b130))).map Grid.toRows)
private def box11663_13_gram93_run0 : Option (Grid 12) := box11663_13_gram93_run0Rows.map Grid.ofRows
private theorem box11663_13_gram93_run0_eq : (box11663_13_gram91_right.bind (run row11663Orientation.signs 11 0xb28682b091b6b28682b0619891b681b361b3b263b130)) = box11663_13_gram93_run0 := by decide +kernel

private theorem box11663_13_gram93_run : box11663_13_gram91_right.bind (run row11663Orientation.signs 11 0xb28682b091b6b28682b0619891b681b361b3b263b130) = box11663_13_gram93_run0 :=
  box11663_13_gram93_run0_eq

private def box11663_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram93_run0 0 0 8 11 (-82387224324217) false).map Grid.toRows)
private def box11663_13_gram93_left : Option (Grid 12) := box11663_13_gram93_leftRows.map Grid.ofRows
private theorem box11663_13_gram93_left_eq : splitChild? row11663Orientation.signs box11663_13_gram93_run0 0 0 8 11 (-82387224324217) false = box11663_13_gram93_left := by decide +kernel

private def box11663_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram93_run0 0 0 8 11 (-82387224324217) true).map Grid.toRows)
private def box11663_13_gram93_right : Option (Grid 12) := box11663_13_gram93_rightRows.map Grid.ofRows
private theorem box11663_13_gram93_right_eq : splitChild? row11663Orientation.signs box11663_13_gram93_run0 0 0 8 11 (-82387224324217) true = box11663_13_gram93_right := by decide +kernel

private def box11663_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram93_left.bind (run row11663Orientation.signs 3 0x81b991b881b3))).map Grid.toRows)
private def box11663_13_gram94_run0 : Option (Grid 12) := box11663_13_gram94_run0Rows.map Grid.ofRows
private theorem box11663_13_gram94_run0_eq : (box11663_13_gram93_left.bind (run row11663Orientation.signs 3 0x81b991b881b3)) = box11663_13_gram94_run0 := by decide +kernel

private theorem box11663_13_gram94_run : box11663_13_gram93_left.bind (run row11663Orientation.signs 3 0x81b991b881b3) = box11663_13_gram94_run0 :=
  box11663_13_gram94_run0_eq

def box11663_13_gram94 : Tree 12 := .close 3 0x81b991b881b3
private theorem box11663_13_gram94_checked : box11663_13_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram94_run (by decide +kernel)

private def box11663_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram93_right.bind (run row11663Orientation.signs 19 0x2061603163212130321061b991b621636132603232b0213061b996b863b891b8b28682b032b0))).map Grid.toRows)
private def box11663_13_gram95_run0 : Option (Grid 12) := box11663_13_gram95_run0Rows.map Grid.ofRows
private theorem box11663_13_gram95_run0_eq : (box11663_13_gram93_right.bind (run row11663Orientation.signs 19 0x2061603163212130321061b991b621636132603232b0213061b996b863b891b8b28682b032b0)) = box11663_13_gram95_run0 := by decide +kernel

private theorem box11663_13_gram95_run : box11663_13_gram93_right.bind (run row11663Orientation.signs 19 0x2061603163212130321061b991b621636132603232b0213061b996b863b891b8b28682b032b0) = box11663_13_gram95_run0 :=
  box11663_13_gram95_run0_eq

def box11663_13_gram95 : Tree 12 := .close 19 0x2061603163212130321061b991b621636132603232b0213061b996b863b891b8b28682b032b0
private theorem box11663_13_gram95_checked : box11663_13_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram95_run (by decide +kernel)

def box11663_13_gram93 : Tree 12 := .split 11 0xb28682b091b6b28682b0619891b681b361b3b263b130 8 11 (-82387224324217) box11663_13_gram94 box11663_13_gram95
private theorem box11663_13_gram93_checked : box11663_13_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram91_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram93_run box11663_13_gram93_left_eq box11663_13_gram93_right_eq box11663_13_gram94_checked box11663_13_gram95_checked

def box11663_13_gram91 : Tree 12 := .split 19 0xb28682b0b28682b0b28682b0b28682b0b28682b0b263619832b091b0b26090b860b881b3b130 3 11 (84331571393966) box11663_13_gram92 box11663_13_gram93
private theorem box11663_13_gram91_checked : box11663_13_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram91_run box11663_13_gram91_left_eq box11663_13_gram91_right_eq box11663_13_gram92_checked box11663_13_gram93_checked

private def box11663_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram90_right.bind (run row11663Orientation.signs 32 0x91b892b6b28682b0b28682b032b0b28682b091b6b2868132613282b032b0213061b86198b2869132813282b032b08130213080b69286b26382b032b060b882b681b361b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_13_gram96_run0 : Option (Grid 12) := box11663_13_gram96_run0Rows.map Grid.ofRows
private theorem box11663_13_gram96_run0_eq : (box11663_13_gram90_right.bind (run row11663Orientation.signs 32 0x91b892b6b28682b0b28682b032b0b28682b091b6b2868132613282b032b0213061b86198b2869132813282b032b08130213080b69286b26382b032b060b882b681b361b3b263603232b0b230b130)) = box11663_13_gram96_run0 := by decide +kernel

private def box11663_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram96_run0.bind (run row11663Orientation.signs 7 0x91b892b6b28682b0b28682b032b0))).map Grid.toRows)
private def box11663_13_gram96_run32 : Option (Grid 12) := box11663_13_gram96_run32Rows.map Grid.ofRows
private theorem box11663_13_gram96_run32_eq : (box11663_13_gram96_run0.bind (run row11663Orientation.signs 7 0x91b892b6b28682b0b28682b032b0)) = box11663_13_gram96_run32 := by decide +kernel

private theorem box11663_13_gram96_run : box11663_13_gram90_right.bind (run row11663Orientation.signs 39 0x91b892b6b28682b0b28682b032b0b28682b091b6b2868132613282b032b0213061b86198b2869132813282b032b08130213080b69286b26382b032b060b882b681b361b3b263603232b0b230b130) = box11663_13_gram96_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0x91b892b6b28682b0b28682b032b0b28682b091b6b2868132613282b032b0213061b86198b2869132813282b032b08130213080b69286b26382b032b060b882b681b361b3b263603232b0b230b130 box11663_13_gram96_run0_eq (box11663_13_gram96_run32_eq)

private def box11663_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram96_run32 0 0 3 11 (84331571393966) false).map Grid.toRows)
private def box11663_13_gram96_left : Option (Grid 12) := box11663_13_gram96_leftRows.map Grid.ofRows
private theorem box11663_13_gram96_left_eq : splitChild? row11663Orientation.signs box11663_13_gram96_run32 0 0 3 11 (84331571393966) false = box11663_13_gram96_left := by decide +kernel

private def box11663_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram96_run32 0 0 3 11 (84331571393966) true).map Grid.toRows)
private def box11663_13_gram96_right : Option (Grid 12) := box11663_13_gram96_rightRows.map Grid.ofRows
private theorem box11663_13_gram96_right_eq : splitChild? row11663Orientation.signs box11663_13_gram96_run32 0 0 3 11 (84331571393966) true = box11663_13_gram96_right := by decide +kernel

private def box11663_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram96_left.bind (run row11663Orientation.signs 20 0x932193b893b692b696b3b2832183932132b0213063b821b892b682b6b28682b381b3b28332b0b230))).map Grid.toRows)
private def box11663_13_gram97_run0 : Option (Grid 12) := box11663_13_gram97_run0Rows.map Grid.ofRows
private theorem box11663_13_gram97_run0_eq : (box11663_13_gram96_left.bind (run row11663Orientation.signs 20 0x932193b893b692b696b3b2832183932132b0213063b821b892b682b6b28682b381b3b28332b0b230)) = box11663_13_gram97_run0 := by decide +kernel

private theorem box11663_13_gram97_run : box11663_13_gram96_left.bind (run row11663Orientation.signs 20 0x932193b893b692b696b3b2832183932132b0213063b821b892b682b6b28682b381b3b28332b0b230) = box11663_13_gram97_run0 :=
  box11663_13_gram97_run0_eq

def box11663_13_gram97 : Tree 12 := .close 20 0x932193b893b692b696b3b2832183932132b0213063b821b892b682b6b28682b381b3b28332b0b230
private theorem box11663_13_gram97_checked : box11663_13_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram97_run (by decide +kernel)

private def box11663_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram96_right.bind (run row11663Orientation.signs 32 0x43614031402164b942934361b43064b94021b4306198429381326132403143214021213042104293218340319321432132b02130421092b6b28642932183403182b032b02130b2864391932182b032b0b1302130))).map Grid.toRows)
private def box11663_13_gram98_run0 : Option (Grid 12) := box11663_13_gram98_run0Rows.map Grid.ofRows
private theorem box11663_13_gram98_run0_eq : (box11663_13_gram96_right.bind (run row11663Orientation.signs 32 0x43614031402164b942934361b43064b94021b4306198429381326132403143214021213042104293218340319321432132b02130421092b6b28642932183403182b032b02130b2864391932182b032b0b1302130)) = box11663_13_gram98_run0 := by decide +kernel

private def box11663_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram98_run0.bind (run row11663Orientation.signs 10 0x43614031402164b942934361b43064b94021b430))).map Grid.toRows)
private def box11663_13_gram98_run32 : Option (Grid 12) := box11663_13_gram98_run32Rows.map Grid.ofRows
private theorem box11663_13_gram98_run32_eq : (box11663_13_gram98_run0.bind (run row11663Orientation.signs 10 0x43614031402164b942934361b43064b94021b430)) = box11663_13_gram98_run32 := by decide +kernel

private theorem box11663_13_gram98_run : box11663_13_gram96_right.bind (run row11663Orientation.signs 42 0x43614031402164b942934361b43064b94021b4306198429381326132403143214021213042104293218340319321432132b02130421092b6b28642932183403182b032b02130b2864391932182b032b0b1302130) = box11663_13_gram98_run32 :=
  run_from_eq row11663Orientation.signs 32 10 0x43614031402164b942934361b43064b94021b4306198429381326132403143214021213042104293218340319321432132b02130421092b6b28642932183403182b032b02130b2864391932182b032b0b1302130 box11663_13_gram98_run0_eq (box11663_13_gram98_run32_eq)

private def box11663_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram98_run32 0 0 8 11 (-82387224324217) false).map Grid.toRows)
private def box11663_13_gram98_left : Option (Grid 12) := box11663_13_gram98_leftRows.map Grid.ofRows
private theorem box11663_13_gram98_left_eq : splitChild? row11663Orientation.signs box11663_13_gram98_run32 0 0 8 11 (-82387224324217) false = box11663_13_gram98_left := by decide +kernel

private def box11663_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram98_run32 0 0 8 11 (-82387224324217) true).map Grid.toRows)
private def box11663_13_gram98_right : Option (Grid 12) := box11663_13_gram98_rightRows.map Grid.ofRows
private theorem box11663_13_gram98_right_eq : splitChild? row11663Orientation.signs box11663_13_gram98_run32 0 0 8 11 (-82387224324217) true = box11663_13_gram98_right := by decide +kernel

private def box11663_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram98_left.bind (run row11663Orientation.signs 19 0x8021218081b991b880b62183814381326032436182b032b0b28084b964b996b861b882b6b430))).map Grid.toRows)
private def box11663_13_gram99_run0 : Option (Grid 12) := box11663_13_gram99_run0Rows.map Grid.ofRows
private theorem box11663_13_gram99_run0_eq : (box11663_13_gram98_left.bind (run row11663Orientation.signs 19 0x8021218081b991b880b62183814381326032436182b032b0b28084b964b996b861b882b6b430)) = box11663_13_gram99_run0 := by decide +kernel

private theorem box11663_13_gram99_run : box11663_13_gram98_left.bind (run row11663Orientation.signs 19 0x8021218081b991b880b62183814381326032436182b032b0b28084b964b996b861b882b6b430) = box11663_13_gram99_run0 :=
  box11663_13_gram99_run0_eq

def box11663_13_gram99 : Tree 12 := .close 19 0x8021218081b991b880b62183814381326032436182b032b0b28084b964b996b861b882b6b430
private theorem box11663_13_gram99_checked : box11663_13_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram99_run (by decide +kernel)

private def box11663_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram98_right.bind (run row11663Orientation.signs 14 0x9362963292319321213093b893b6928682b321b332b063b8b28682b3))).map Grid.toRows)
private def box11663_13_gram100_run0 : Option (Grid 12) := box11663_13_gram100_run0Rows.map Grid.ofRows
private theorem box11663_13_gram100_run0_eq : (box11663_13_gram98_right.bind (run row11663Orientation.signs 14 0x9362963292319321213093b893b6928682b321b332b063b8b28682b3)) = box11663_13_gram100_run0 := by decide +kernel

private theorem box11663_13_gram100_run : box11663_13_gram98_right.bind (run row11663Orientation.signs 14 0x9362963292319321213093b893b6928682b321b332b063b8b28682b3) = box11663_13_gram100_run0 :=
  box11663_13_gram100_run0_eq

def box11663_13_gram100 : Tree 12 := .close 14 0x9362963292319321213093b893b6928682b321b332b063b8b28682b3
private theorem box11663_13_gram100_checked : box11663_13_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram100_run (by decide +kernel)

def box11663_13_gram98 : Tree 12 := .split 42 0x43614031402164b942934361b43064b94021b4306198429381326132403143214021213042104293218340319321432132b02130421092b6b28642932183403182b032b02130b2864391932182b032b0b1302130 8 11 (-82387224324217) box11663_13_gram99 box11663_13_gram100
private theorem box11663_13_gram98_checked : box11663_13_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram98_run box11663_13_gram98_left_eq box11663_13_gram98_right_eq box11663_13_gram99_checked box11663_13_gram100_checked

def box11663_13_gram96 : Tree 12 := .split 39 0x91b892b6b28682b0b28682b032b0b28682b091b6b2868132613282b032b0213061b86198b2869132813282b032b08130213080b69286b26382b032b060b882b681b361b3b263603232b0b230b130 3 11 (84331571393966) box11663_13_gram97 box11663_13_gram98
private theorem box11663_13_gram96_checked : box11663_13_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram96_run box11663_13_gram96_left_eq box11663_13_gram96_right_eq box11663_13_gram97_checked box11663_13_gram98_checked

def box11663_13_gram90 : Tree 12 := .split 3 0x96b8a3b893b8 0 11 (122764531558879) box11663_13_gram91 box11663_13_gram96
private theorem box11663_13_gram90_checked : box11663_13_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram90_run box11663_13_gram90_left_eq box11663_13_gram90_right_eq box11663_13_gram91_checked box11663_13_gram96_checked

def box11663_13_gram86 : Tree 12 := .split 2 0x60b3b130 8 11 (-93328210768595) box11663_13_gram87 box11663_13_gram90
theorem box11663_13_gram86_checked : box11663_13_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram86_run box11663_13_gram86_left_eq box11663_13_gram86_right_eq box11663_13_gram87_checked box11663_13_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
