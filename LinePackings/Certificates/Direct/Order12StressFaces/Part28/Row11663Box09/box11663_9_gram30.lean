module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds

/-! # Gram checks for row 11663 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_9_gram30_run0 : Option (Grid 12) := box11663_9_gram30_run0Rows.map Grid.ofRows
private theorem box11663_9_gram30_run0_eq : (box11663_9_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_9_gram30_run0 := by decide +kernel

private theorem box11663_9_gram30_run : box11663_9_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_9_gram30_run0 :=
  box11663_9_gram30_run0_eq

private def box11663_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram30_run0 0 0 0 11 (135268864366168) false).map Grid.toRows)
private def box11663_9_gram30_left : Option (Grid 12) := box11663_9_gram30_leftRows.map Grid.ofRows
private theorem box11663_9_gram30_left_eq : splitChild? row11663Orientation.signs box11663_9_gram30_run0 0 0 0 11 (135268864366168) false = box11663_9_gram30_left := by decide +kernel

private def box11663_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram30_run0 0 0 0 11 (135268864366168) true).map Grid.toRows)
private def box11663_9_gram30_right : Option (Grid 12) := box11663_9_gram30_rightRows.map Grid.ofRows
private theorem box11663_9_gram30_right_eq : splitChild? row11663Orientation.signs box11663_9_gram30_run0 0 0 0 11 (135268864366168) true = box11663_9_gram30_right := by decide +kernel

private theorem box11663_9_gram31_run : box11663_9_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram30_left

private def box11663_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram30_left 0 0 3 11 (69358615698395) false).map Grid.toRows)
private def box11663_9_gram31_left : Option (Grid 12) := box11663_9_gram31_leftRows.map Grid.ofRows
private theorem box11663_9_gram31_left_eq : splitChild? row11663Orientation.signs box11663_9_gram30_left 0 0 3 11 (69358615698395) false = box11663_9_gram31_left := by decide +kernel

private def box11663_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram30_left 0 0 3 11 (69358615698395) true).map Grid.toRows)
private def box11663_9_gram31_right : Option (Grid 12) := box11663_9_gram31_rightRows.map Grid.ofRows
private theorem box11663_9_gram31_right_eq : splitChild? row11663Orientation.signs box11663_9_gram30_left 0 0 3 11 (69358615698395) true = box11663_9_gram31_right := by decide +kernel

private theorem box11663_9_gram32_run : box11663_9_gram31_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram31_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram31_left

private def box11663_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram31_left 0 0 8 11 (-160649832626974) false).map Grid.toRows)
private def box11663_9_gram32_left : Option (Grid 12) := box11663_9_gram32_leftRows.map Grid.ofRows
private theorem box11663_9_gram32_left_eq : splitChild? row11663Orientation.signs box11663_9_gram31_left 0 0 8 11 (-160649832626974) false = box11663_9_gram32_left := by decide +kernel

private def box11663_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram31_left 0 0 8 11 (-160649832626974) true).map Grid.toRows)
private def box11663_9_gram32_right : Option (Grid 12) := box11663_9_gram32_rightRows.map Grid.ofRows
private theorem box11663_9_gram32_right_eq : splitChild? row11663Orientation.signs box11663_9_gram31_left 0 0 8 11 (-160649832626974) true = box11663_9_gram32_right := by decide +kernel

private def box11663_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram32_left.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_9_gram33_run0 : Option (Grid 12) := box11663_9_gram33_run0Rows.map Grid.ofRows
private theorem box11663_9_gram33_run0_eq : (box11663_9_gram32_left.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_9_gram33_run0 := by decide +kernel

private theorem box11663_9_gram33_run : box11663_9_gram32_left.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_9_gram33_run0 :=
  box11663_9_gram33_run0_eq

def box11663_9_gram33 : Tree 12 := .close 1 0xa3b8
private theorem box11663_9_gram33_checked : box11663_9_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram33_run (by decide +kernel)

private def box11663_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram32_right.bind (run row11663Orientation.signs 1 0x84b9))).map Grid.toRows)
private def box11663_9_gram34_run0 : Option (Grid 12) := box11663_9_gram34_run0Rows.map Grid.ofRows
private theorem box11663_9_gram34_run0_eq : (box11663_9_gram32_right.bind (run row11663Orientation.signs 1 0x84b9)) = box11663_9_gram34_run0 := by decide +kernel

private theorem box11663_9_gram34_run : box11663_9_gram32_right.bind (run row11663Orientation.signs 1 0x84b9) = box11663_9_gram34_run0 :=
  box11663_9_gram34_run0_eq

private def box11663_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram34_run0 0 0 0 11 (99162175445331) false).map Grid.toRows)
private def box11663_9_gram34_left : Option (Grid 12) := box11663_9_gram34_leftRows.map Grid.ofRows
private theorem box11663_9_gram34_left_eq : splitChild? row11663Orientation.signs box11663_9_gram34_run0 0 0 0 11 (99162175445331) false = box11663_9_gram34_left := by decide +kernel

private def box11663_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram34_run0 0 0 0 11 (99162175445331) true).map Grid.toRows)
private def box11663_9_gram34_right : Option (Grid 12) := box11663_9_gram34_rightRows.map Grid.ofRows
private theorem box11663_9_gram34_right_eq : splitChild? row11663Orientation.signs box11663_9_gram34_run0 0 0 0 11 (99162175445331) true = box11663_9_gram34_right := by decide +kernel

private def box11663_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram34_left.bind (run row11663Orientation.signs 32 0x843184b981b991b8b1989184b480813084b980b6603232b0b48084b9b263b48084b94031b480438184314031813080b660324381843132b0813080b6b263603232b0b26332b081b3b26332b0b130))).map Grid.toRows)
private def box11663_9_gram35_run0 : Option (Grid 12) := box11663_9_gram35_run0Rows.map Grid.ofRows
private theorem box11663_9_gram35_run0_eq : (box11663_9_gram34_left.bind (run row11663Orientation.signs 32 0x843184b981b991b8b1989184b480813084b980b6603232b0b48084b9b263b48084b94031b480438184314031813080b660324381843132b0813080b6b263603232b0b26332b081b3b26332b0b130)) = box11663_9_gram35_run0 := by decide +kernel

private def box11663_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram35_run0.bind (run row11663Orientation.signs 7 0x843184b981b991b8b1989184b480))).map Grid.toRows)
private def box11663_9_gram35_run32 : Option (Grid 12) := box11663_9_gram35_run32Rows.map Grid.ofRows
private theorem box11663_9_gram35_run32_eq : (box11663_9_gram35_run0.bind (run row11663Orientation.signs 7 0x843184b981b991b8b1989184b480)) = box11663_9_gram35_run32 := by decide +kernel

private theorem box11663_9_gram35_run : box11663_9_gram34_left.bind (run row11663Orientation.signs 39 0x843184b981b991b8b1989184b480813084b980b6603232b0b48084b9b263b48084b94031b480438184314031813080b660324381843132b0813080b6b263603232b0b26332b081b3b26332b0b130) = box11663_9_gram35_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0x843184b981b991b8b1989184b480813084b980b6603232b0b48084b9b263b48084b94031b480438184314031813080b660324381843132b0813080b6b263603232b0b26332b081b3b26332b0b130 box11663_9_gram35_run0_eq (box11663_9_gram35_run32_eq)

def box11663_9_gram35 : Tree 12 := .close 39 0x843184b981b991b8b1989184b480813084b980b6603232b0b48084b9b263b48084b94031b480438184314031813080b660324381843132b0813080b6b263603232b0b26332b081b3b26332b0b130
private theorem box11663_9_gram35_checked : box11663_9_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram35_run (by decide +kernel)

private def box11663_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram34_right.bind (run row11663Orientation.signs 19 0x3182813282312130321082b6218332b0b280b230213082b680b681b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_9_gram36_run0 : Option (Grid 12) := box11663_9_gram36_run0Rows.map Grid.ofRows
private theorem box11663_9_gram36_run0_eq : (box11663_9_gram34_right.bind (run row11663Orientation.signs 19 0x3182813282312130321082b6218332b0b280b230213082b680b681b3b263603232b0b230b130)) = box11663_9_gram36_run0 := by decide +kernel

private theorem box11663_9_gram36_run : box11663_9_gram34_right.bind (run row11663Orientation.signs 19 0x3182813282312130321082b6218332b0b280b230213082b680b681b3b263603232b0b230b130) = box11663_9_gram36_run0 :=
  box11663_9_gram36_run0_eq

def box11663_9_gram36 : Tree 12 := .close 19 0x3182813282312130321082b6218332b0b280b230213082b680b681b3b263603232b0b230b130
private theorem box11663_9_gram36_checked : box11663_9_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram36_run (by decide +kernel)

def box11663_9_gram34 : Tree 12 := .split 1 0x84b9 0 11 (99162175445331) box11663_9_gram35 box11663_9_gram36
private theorem box11663_9_gram34_checked : box11663_9_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram34_run box11663_9_gram34_left_eq box11663_9_gram34_right_eq box11663_9_gram35_checked box11663_9_gram36_checked

def box11663_9_gram32 : Tree 12 := .split 0 0x0 8 11 (-160649832626974) box11663_9_gram33 box11663_9_gram34
private theorem box11663_9_gram32_checked : box11663_9_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram32_run box11663_9_gram32_left_eq box11663_9_gram32_right_eq box11663_9_gram33_checked box11663_9_gram34_checked

private def box11663_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram31_right.bind (run row11663Orientation.signs 12 0x81b3a073603232b0b13084b9a3b882b670b3b083b263b830))).map Grid.toRows)
private def box11663_9_gram37_run0 : Option (Grid 12) := box11663_9_gram37_run0Rows.map Grid.ofRows
private theorem box11663_9_gram37_run0_eq : (box11663_9_gram31_right.bind (run row11663Orientation.signs 12 0x81b3a073603232b0b13084b9a3b882b670b3b083b263b830)) = box11663_9_gram37_run0 := by decide +kernel

private theorem box11663_9_gram37_run : box11663_9_gram31_right.bind (run row11663Orientation.signs 12 0x81b3a073603232b0b13084b9a3b882b670b3b083b263b830) = box11663_9_gram37_run0 :=
  box11663_9_gram37_run0_eq

private def box11663_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram37_run0 0 0 8 11 (-145970209930409) false).map Grid.toRows)
private def box11663_9_gram37_left : Option (Grid 12) := box11663_9_gram37_leftRows.map Grid.ofRows
private theorem box11663_9_gram37_left_eq : splitChild? row11663Orientation.signs box11663_9_gram37_run0 0 0 8 11 (-145970209930409) false = box11663_9_gram37_left := by decide +kernel

private def box11663_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram37_run0 0 0 8 11 (-145970209930409) true).map Grid.toRows)
private def box11663_9_gram37_right : Option (Grid 12) := box11663_9_gram37_rightRows.map Grid.ofRows
private theorem box11663_9_gram37_right_eq : splitChild? row11663Orientation.signs box11663_9_gram37_run0 0 0 8 11 (-145970209930409) true = box11663_9_gram37_right := by decide +kernel

private def box11663_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram37_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_9_gram38_run0 : Option (Grid 12) := box11663_9_gram38_run0Rows.map Grid.ofRows
private theorem box11663_9_gram38_run0_eq : (box11663_9_gram37_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_9_gram38_run0 := by decide +kernel

private theorem box11663_9_gram38_run : box11663_9_gram37_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_9_gram38_run0 :=
  box11663_9_gram38_run0_eq

def box11663_9_gram38 : Tree 12 := .close 1 0xb083
private theorem box11663_9_gram38_checked : box11663_9_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram38_run (by decide +kernel)

private def box11663_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram37_right.bind (run row11663Orientation.signs 32 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b098609892b680b62183603290a14381403132b08490b26091b86098a183a08390a143818431403191a0813090b890b680b6a183a08390834381813096b893b860b880b6))).map Grid.toRows)
private def box11663_9_gram39_run0 : Option (Grid 12) := box11663_9_gram39_run0Rows.map Grid.ofRows
private theorem box11663_9_gram39_run0_eq : (box11663_9_gram37_right.bind (run row11663Orientation.signs 32 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b098609892b680b62183603290a14381403132b08490b26091b86098a183a08390a143818431403191a0813090b890b680b6a183a08390834381813096b893b860b880b6)) = box11663_9_gram39_run0 := by decide +kernel

private def box11663_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram39_run0.bind (run row11663Orientation.signs 32 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b0986098))).map Grid.toRows)
private def box11663_9_gram39_run32 : Option (Grid 12) := box11663_9_gram39_run32Rows.map Grid.ofRows
private theorem box11663_9_gram39_run32_eq : (box11663_9_gram39_run0.bind (run row11663Orientation.signs 32 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b0986098)) = box11663_9_gram39_run32 := by decide +kernel

private def box11663_9_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram39_run32.bind (run row11663Orientation.signs 30 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b9))).map Grid.toRows)
private def box11663_9_gram39_run64 : Option (Grid 12) := box11663_9_gram39_run64Rows.map Grid.ofRows
private theorem box11663_9_gram39_run64_eq : (box11663_9_gram39_run32.bind (run row11663Orientation.signs 30 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b9)) = box11663_9_gram39_run64 := by decide +kernel

private theorem box11663_9_gram39_run : box11663_9_gram37_right.bind (run row11663Orientation.signs 94 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b098609892b680b62183603290a14381403132b08490b26091b86098a183a08390a143818431403191a0813090b890b680b6a183a08390834381813096b893b860b880b6) = box11663_9_gram39_run64 :=
  run_from_eq row11663Orientation.signs 32 62 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b098609892b680b62183603290a14381403132b08490b26091b86098a183a08390a143818431403191a0813090b890b680b6a183a08390834381813096b893b860b880b6 box11663_9_gram39_run0_eq (run_from_eq row11663Orientation.signs 32 30 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b0986098 box11663_9_gram39_run32_eq (box11663_9_gram39_run64_eq))

def box11663_9_gram39 : Tree 12 := .close 94 0x642064b9b4986098409842a5a293429392639632a4b1843192314031932132b0ba80b380938092809180b260b430b1308130213063204310821084b990b8b498b198b0986098409880b69263216361326032843182314031932132b0b4a08490ba80b380938092809180b260813061302130632090b86198b098609892b680b62183603290a14381403132b08490b26091b86098a183a08390a143818431403191a0813090b890b680b6a183a08390834381813096b893b860b880b6
private theorem box11663_9_gram39_checked : box11663_9_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram39_run (by decide +kernel)

def box11663_9_gram37 : Tree 12 := .split 12 0x81b3a073603232b0b13084b9a3b882b670b3b083b263b830 8 11 (-145970209930409) box11663_9_gram38 box11663_9_gram39
private theorem box11663_9_gram37_checked : box11663_9_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram37_run box11663_9_gram37_left_eq box11663_9_gram37_right_eq box11663_9_gram38_checked box11663_9_gram39_checked

def box11663_9_gram31 : Tree 12 := .split 0 0x0 3 11 (69358615698395) box11663_9_gram32 box11663_9_gram37
private theorem box11663_9_gram31_checked : box11663_9_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram31_run box11663_9_gram31_left_eq box11663_9_gram31_right_eq box11663_9_gram32_checked box11663_9_gram37_checked

private def box11663_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_9_gram40_run0 : Option (Grid 12) := box11663_9_gram40_run0Rows.map Grid.ofRows
private theorem box11663_9_gram40_run0_eq : (box11663_9_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_9_gram40_run0 := by decide +kernel

private theorem box11663_9_gram40_run : box11663_9_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_9_gram40_run0 :=
  box11663_9_gram40_run0_eq

private def box11663_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram40_run0 0 0 3 11 (69358615698395) false).map Grid.toRows)
private def box11663_9_gram40_left : Option (Grid 12) := box11663_9_gram40_leftRows.map Grid.ofRows
private theorem box11663_9_gram40_left_eq : splitChild? row11663Orientation.signs box11663_9_gram40_run0 0 0 3 11 (69358615698395) false = box11663_9_gram40_left := by decide +kernel

private def box11663_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram40_run0 0 0 3 11 (69358615698395) true).map Grid.toRows)
private def box11663_9_gram40_right : Option (Grid 12) := box11663_9_gram40_rightRows.map Grid.ofRows
private theorem box11663_9_gram40_right_eq : splitChild? row11663Orientation.signs box11663_9_gram40_run0 0 0 3 11 (69358615698395) true = box11663_9_gram40_right := by decide +kernel

private def box11663_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram40_left.bind (run row11663Orientation.signs 10 0x632032b660b3b230b32032b6b230b32032b6b230))).map Grid.toRows)
private def box11663_9_gram41_run0 : Option (Grid 12) := box11663_9_gram41_run0Rows.map Grid.ofRows
private theorem box11663_9_gram41_run0_eq : (box11663_9_gram40_left.bind (run row11663Orientation.signs 10 0x632032b660b3b230b32032b6b230b32032b6b230)) = box11663_9_gram41_run0 := by decide +kernel

private theorem box11663_9_gram41_run : box11663_9_gram40_left.bind (run row11663Orientation.signs 10 0x632032b660b3b230b32032b6b230b32032b6b230) = box11663_9_gram41_run0 :=
  box11663_9_gram41_run0_eq

def box11663_9_gram41 : Tree 12 := .close 10 0x632032b660b3b230b32032b6b230b32032b6b230
private theorem box11663_9_gram41_checked : box11663_9_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram41_run (by decide +kernel)

private def box11663_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram40_right.bind (run row11663Orientation.signs 4 0xa3b882b687b3b863))).map Grid.toRows)
private def box11663_9_gram42_run0 : Option (Grid 12) := box11663_9_gram42_run0Rows.map Grid.ofRows
private theorem box11663_9_gram42_run0_eq : (box11663_9_gram40_right.bind (run row11663Orientation.signs 4 0xa3b882b687b3b863)) = box11663_9_gram42_run0 := by decide +kernel

private theorem box11663_9_gram42_run : box11663_9_gram40_right.bind (run row11663Orientation.signs 4 0xa3b882b687b3b863) = box11663_9_gram42_run0 :=
  box11663_9_gram42_run0_eq

private def box11663_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram42_run0 0 0 8 11 (-152452965501389) false).map Grid.toRows)
private def box11663_9_gram42_left : Option (Grid 12) := box11663_9_gram42_leftRows.map Grid.ofRows
private theorem box11663_9_gram42_left_eq : splitChild? row11663Orientation.signs box11663_9_gram42_run0 0 0 8 11 (-152452965501389) false = box11663_9_gram42_left := by decide +kernel

private def box11663_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram42_run0 0 0 8 11 (-152452965501389) true).map Grid.toRows)
private def box11663_9_gram42_right : Option (Grid 12) := box11663_9_gram42_rightRows.map Grid.ofRows
private theorem box11663_9_gram42_right_eq : splitChild? row11663Orientation.signs box11663_9_gram42_run0 0 0 8 11 (-152452965501389) true = box11663_9_gram42_right := by decide +kernel

private def box11663_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram42_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_9_gram43_run0 : Option (Grid 12) := box11663_9_gram43_run0Rows.map Grid.ofRows
private theorem box11663_9_gram43_run0_eq : (box11663_9_gram42_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_9_gram43_run0 := by decide +kernel

private theorem box11663_9_gram43_run : box11663_9_gram42_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_9_gram43_run0 :=
  box11663_9_gram43_run0_eq

def box11663_9_gram43 : Tree 12 := .close 1 0xb083
private theorem box11663_9_gram43_checked : box11663_9_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram43_run (by decide +kernel)

private theorem box11663_9_gram44_run : box11663_9_gram42_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram42_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram42_right

private def box11663_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram42_right 0 0 0 11 (171375553287004) false).map Grid.toRows)
private def box11663_9_gram44_left : Option (Grid 12) := box11663_9_gram44_leftRows.map Grid.ofRows
private theorem box11663_9_gram44_left_eq : splitChild? row11663Orientation.signs box11663_9_gram42_right 0 0 0 11 (171375553287004) false = box11663_9_gram44_left := by decide +kernel

private def box11663_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram42_right 0 0 0 11 (171375553287004) true).map Grid.toRows)
private def box11663_9_gram44_right : Option (Grid 12) := box11663_9_gram44_rightRows.map Grid.ofRows
private theorem box11663_9_gram44_right_eq : splitChild? row11663Orientation.signs box11663_9_gram42_right 0 0 0 11 (171375553287004) true = box11663_9_gram44_right := by decide +kernel

private def box11663_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram44_left.bind (run row11663Orientation.signs 10 0x318281328231213032102183213081b332b0b130))).map Grid.toRows)
private def box11663_9_gram45_run0 : Option (Grid 12) := box11663_9_gram45_run0Rows.map Grid.ofRows
private theorem box11663_9_gram45_run0_eq : (box11663_9_gram44_left.bind (run row11663Orientation.signs 10 0x318281328231213032102183213081b332b0b130)) = box11663_9_gram45_run0 := by decide +kernel

private theorem box11663_9_gram45_run : box11663_9_gram44_left.bind (run row11663Orientation.signs 10 0x318281328231213032102183213081b332b0b130) = box11663_9_gram45_run0 :=
  box11663_9_gram45_run0_eq

def box11663_9_gram45 : Tree 12 := .close 10 0x318281328231213032102183213081b332b0b130
private theorem box11663_9_gram45_checked : box11663_9_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box11663_9_gram45_run (by decide +kernel)

private def box11663_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram44_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230))).map Grid.toRows)
private def box11663_9_gram46_run0 : Option (Grid 12) := box11663_9_gram46_run0Rows.map Grid.ofRows
private theorem box11663_9_gram46_run0_eq : (box11663_9_gram44_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230)) = box11663_9_gram46_run0 := by decide +kernel

private theorem box11663_9_gram46_run : box11663_9_gram44_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230) = box11663_9_gram46_run0 :=
  box11663_9_gram46_run0_eq

def box11663_9_gram46 : Tree 12 := .close 12 0x321032a82183817272b02130a2b882b672b670b332b0b230
private theorem box11663_9_gram46_checked : box11663_9_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box11663_9_gram46_run (by decide +kernel)

def box11663_9_gram44 : Tree 12 := .split 0 0x0 0 11 (171375553287004) box11663_9_gram45 box11663_9_gram46
private theorem box11663_9_gram44_checked : box11663_9_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram44_run box11663_9_gram44_left_eq box11663_9_gram44_right_eq box11663_9_gram45_checked box11663_9_gram46_checked

def box11663_9_gram42 : Tree 12 := .split 4 0xa3b882b687b3b863 8 11 (-152452965501389) box11663_9_gram43 box11663_9_gram44
private theorem box11663_9_gram42_checked : box11663_9_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram42_run box11663_9_gram42_left_eq box11663_9_gram42_right_eq box11663_9_gram43_checked box11663_9_gram44_checked

def box11663_9_gram40 : Tree 12 := .split 1 0xb230 3 11 (69358615698395) box11663_9_gram41 box11663_9_gram42
private theorem box11663_9_gram40_checked : box11663_9_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram40_run box11663_9_gram40_left_eq box11663_9_gram40_right_eq box11663_9_gram41_checked box11663_9_gram42_checked

def box11663_9_gram30 : Tree 12 := .split 1 0xb286 0 11 (135268864366168) box11663_9_gram31 box11663_9_gram40
theorem box11663_9_gram30_checked : box11663_9_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram30_run box11663_9_gram30_left_eq box11663_9_gram30_right_eq box11663_9_gram31_checked box11663_9_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
