module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram145_run : box12112_27_gram113_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram113_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram113_right

private def box12112_27_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_right 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram145_left : Option (Grid 12) := box12112_27_gram145_leftRows.map Grid.ofRows
private theorem box12112_27_gram145_left_eq : splitChild? row12112Orientation.signs box12112_27_gram113_right 0 0 2 3 (40611498548930) false = box12112_27_gram145_left := by decide +kernel

private def box12112_27_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_right 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram145_right : Option (Grid 12) := box12112_27_gram145_rightRows.map Grid.ofRows
private theorem box12112_27_gram145_right_eq : splitChild? row12112Orientation.signs box12112_27_gram113_right 0 0 2 3 (40611498548930) true = box12112_27_gram145_right := by decide +kernel

private def box12112_27_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram145_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130))).map Grid.toRows)
private def box12112_27_gram146_run0 : Option (Grid 12) := box12112_27_gram146_run0Rows.map Grid.ofRows
private theorem box12112_27_gram146_run0_eq : (box12112_27_gram145_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130)) = box12112_27_gram146_run0 := by decide +kernel

private theorem box12112_27_gram146_run : box12112_27_gram145_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130) = box12112_27_gram146_run0 :=
  box12112_27_gram146_run0_eq

private def box12112_27_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram146_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram146_left : Option (Grid 12) := box12112_27_gram146_leftRows.map Grid.ofRows
private theorem box12112_27_gram146_left_eq : splitChild? row12112Orientation.signs box12112_27_gram146_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram146_left := by decide +kernel

private def box12112_27_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram146_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram146_right : Option (Grid 12) := box12112_27_gram146_rightRows.map Grid.ofRows
private theorem box12112_27_gram146_right_eq : splitChild? row12112Orientation.signs box12112_27_gram146_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram146_right := by decide +kernel

private def box12112_27_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram146_left.bind (run row12112Orientation.signs 9 0xb263b372b263b163b372b276768386326132))).map Grid.toRows)
private def box12112_27_gram147_run0 : Option (Grid 12) := box12112_27_gram147_run0Rows.map Grid.ofRows
private theorem box12112_27_gram147_run0_eq : (box12112_27_gram146_left.bind (run row12112Orientation.signs 9 0xb263b372b263b163b372b276768386326132)) = box12112_27_gram147_run0 := by decide +kernel

private theorem box12112_27_gram147_run : box12112_27_gram146_left.bind (run row12112Orientation.signs 9 0xb263b372b263b163b372b276768386326132) = box12112_27_gram147_run0 :=
  box12112_27_gram147_run0_eq

private def box12112_27_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram147_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram147_left : Option (Grid 12) := box12112_27_gram147_leftRows.map Grid.ofRows
private theorem box12112_27_gram147_left_eq : splitChild? row12112Orientation.signs box12112_27_gram147_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram147_left := by decide +kernel

private def box12112_27_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram147_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram147_right : Option (Grid 12) := box12112_27_gram147_rightRows.map Grid.ofRows
private theorem box12112_27_gram147_right_eq : splitChild? row12112Orientation.signs box12112_27_gram147_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram147_right := by decide +kernel

private def box12112_27_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram147_left.bind (run row12112Orientation.signs 18 0xa8b5b532b873b263b3729283b263b3729365b263653295869286a28572835382b3728632))).map Grid.toRows)
private def box12112_27_gram148_run0 : Option (Grid 12) := box12112_27_gram148_run0Rows.map Grid.ofRows
private theorem box12112_27_gram148_run0_eq : (box12112_27_gram147_left.bind (run row12112Orientation.signs 18 0xa8b5b532b873b263b3729283b263b3729365b263653295869286a28572835382b3728632)) = box12112_27_gram148_run0 := by decide +kernel

private theorem box12112_27_gram148_run : box12112_27_gram147_left.bind (run row12112Orientation.signs 18 0xa8b5b532b873b263b3729283b263b3729365b263653295869286a28572835382b3728632) = box12112_27_gram148_run0 :=
  box12112_27_gram148_run0_eq

private def box12112_27_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram148_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram148_left : Option (Grid 12) := box12112_27_gram148_leftRows.map Grid.ofRows
private theorem box12112_27_gram148_left_eq : splitChild? row12112Orientation.signs box12112_27_gram148_run0 0 0 2 3 (34420791643567) false = box12112_27_gram148_left := by decide +kernel

private def box12112_27_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram148_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram148_right : Option (Grid 12) := box12112_27_gram148_rightRows.map Grid.ofRows
private theorem box12112_27_gram148_right_eq : splitChild? row12112Orientation.signs box12112_27_gram148_run0 0 0 2 3 (34420791643567) true = box12112_27_gram148_right := by decide +kernel

private def box12112_27_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram148_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b194b873b5635163b972b3729172b962b83275326532b1327283b263926381635382b372936261322130))).map Grid.toRows)
private def box12112_27_gram149_run0 : Option (Grid 12) := box12112_27_gram149_run0Rows.map Grid.ofRows
private theorem box12112_27_gram149_run0_eq : (box12112_27_gram148_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b194b873b5635163b972b3729172b962b83275326532b1327283b263926381635382b372936261322130)) = box12112_27_gram149_run0 := by decide +kernel

private theorem box12112_27_gram149_run : box12112_27_gram148_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b194b873b5635163b972b3729172b962b83275326532b1327283b263926381635382b372936261322130) = box12112_27_gram149_run0 :=
  box12112_27_gram149_run0_eq

def box12112_27_gram149 : Tree 12 := .close 26 0x51baa1b8a187a8b5a7b5b194b873b5635163b972b3729172b962b83275326532b1327283b263926381635382b372936261322130
private theorem box12112_27_gram149_checked : box12112_27_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram149_run (by decide +kernel)

private def box12112_27_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram148_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b5635382a1829182b372b832b5326532b132813251322130))).map Grid.toRows)
private def box12112_27_gram150_run0 : Option (Grid 12) := box12112_27_gram150_run0Rows.map Grid.ofRows
private theorem box12112_27_gram150_run0_eq : (box12112_27_gram148_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b5635382a1829182b372b832b5326532b132813251322130)) = box12112_27_gram150_run0 := by decide +kernel

private theorem box12112_27_gram150_run : box12112_27_gram148_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b5635382a1829182b372b832b5326532b132813251322130) = box12112_27_gram150_run0 :=
  box12112_27_gram150_run0_eq

def box12112_27_gram150 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5a194b873b5635382a1829182b372b832b5326532b132813251322130
private theorem box12112_27_gram150_checked : box12112_27_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram150_run (by decide +kernel)

def box12112_27_gram148 : Tree 12 := .split 18 0xa8b5b532b873b263b3729283b263b3729365b263653295869286a28572835382b3728632 2 3 (34420791643567) box12112_27_gram149 box12112_27_gram150
private theorem box12112_27_gram148_checked : box12112_27_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram148_run box12112_27_gram148_left_eq box12112_27_gram148_right_eq box12112_27_gram149_checked box12112_27_gram150_checked

private def box12112_27_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram147_right.bind (run row12112Orientation.signs 32 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba9183b263b3729362b532b43242514031431054969563b26392639582b372403193869283b2635163b372936265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_27_gram151_run0 : Option (Grid 12) := box12112_27_gram151_run0Rows.map Grid.ofRows
private theorem box12112_27_gram151_run0_eq : (box12112_27_gram147_right.bind (run row12112Orientation.signs 32 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba9183b263b3729362b532b43242514031431054969563b26392639582b372403193869283b2635163b372936265325132438192867283b2635382b37286328132)) = box12112_27_gram151_run0 := by decide +kernel

private def box12112_27_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram151_run0.bind (run row12112Orientation.signs 16 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba))).map Grid.toRows)
private def box12112_27_gram151_run32 : Option (Grid 12) := box12112_27_gram151_run32Rows.map Grid.ofRows
private theorem box12112_27_gram151_run32_eq : (box12112_27_gram151_run0.bind (run row12112Orientation.signs 16 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba)) = box12112_27_gram151_run32 := by decide +kernel

private theorem box12112_27_gram151_run : box12112_27_gram147_right.bind (run row12112Orientation.signs 48 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba9183b263b3729362b532b43242514031431054969563b26392639582b372403193869283b2635163b372936265325132438192867283b2635382b37286328132) = box12112_27_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba9183b263b3729362b532b43242514031431054969563b26392639582b372403193869283b2635163b372936265325132438192867283b2635382b37286328132 box12112_27_gram151_run0_eq (box12112_27_gram151_run32_eq)

def box12112_27_gram151 : Tree 12 := .close 48 0x614343b2b342b43243614231432142966194645343b2b372b4324251431054ba9183b263b3729362b532b43242514031431054969563b26392639582b372403193869283b2635163b372936265325132438192867283b2635382b37286328132
private theorem box12112_27_gram151_checked : box12112_27_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram151_run (by decide +kernel)

def box12112_27_gram147 : Tree 12 := .split 9 0xb263b372b263b163b372b276768386326132 2 8 (-129109500293379) box12112_27_gram148 box12112_27_gram151
private theorem box12112_27_gram147_checked : box12112_27_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram147_run box12112_27_gram147_left_eq box12112_27_gram147_right_eq box12112_27_gram148_checked box12112_27_gram151_checked

private def box12112_27_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram146_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629286b276b16586327632))).map Grid.toRows)
private def box12112_27_gram152_run0 : Option (Grid 12) := box12112_27_gram152_run0Rows.map Grid.ofRows
private theorem box12112_27_gram152_run0_eq : (box12112_27_gram146_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629286b276b16586327632)) = box12112_27_gram152_run0 := by decide +kernel

private theorem box12112_27_gram152_run : box12112_27_gram146_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629286b276b16586327632) = box12112_27_gram152_run0 :=
  box12112_27_gram152_run0_eq

private def box12112_27_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram152_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram152_left : Option (Grid 12) := box12112_27_gram152_leftRows.map Grid.ofRows
private theorem box12112_27_gram152_left_eq : splitChild? row12112Orientation.signs box12112_27_gram152_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram152_left := by decide +kernel

private def box12112_27_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram152_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram152_right : Option (Grid 12) := box12112_27_gram152_rightRows.map Grid.ofRows
private theorem box12112_27_gram152_right_eq : splitChild? row12112Orientation.signs box12112_27_gram152_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram152_right := by decide +kernel

private def box12112_27_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram152_left.bind (run row12112Orientation.signs 17 0xa253a3b5a385a8b5b873b372b832b532b263b37292867283b26381635382b3728632))).map Grid.toRows)
private def box12112_27_gram153_run0 : Option (Grid 12) := box12112_27_gram153_run0Rows.map Grid.ofRows
private theorem box12112_27_gram153_run0_eq : (box12112_27_gram152_left.bind (run row12112Orientation.signs 17 0xa253a3b5a385a8b5b873b372b832b532b263b37292867283b26381635382b3728632)) = box12112_27_gram153_run0 := by decide +kernel

private theorem box12112_27_gram153_run : box12112_27_gram152_left.bind (run row12112Orientation.signs 17 0xa253a3b5a385a8b5b873b372b832b532b263b37292867283b26381635382b3728632) = box12112_27_gram153_run0 :=
  box12112_27_gram153_run0_eq

private def box12112_27_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram153_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram153_left : Option (Grid 12) := box12112_27_gram153_leftRows.map Grid.ofRows
private theorem box12112_27_gram153_left_eq : splitChild? row12112Orientation.signs box12112_27_gram153_run0 0 0 2 3 (34420791643567) false = box12112_27_gram153_left := by decide +kernel

private def box12112_27_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram153_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram153_right : Option (Grid 12) := box12112_27_gram153_rightRows.map Grid.ofRows
private theorem box12112_27_gram153_right_eq : splitChild? row12112Orientation.signs box12112_27_gram153_run0 0 0 2 3 (34420791643567) true = box12112_27_gram153_right := by decide +kernel

private def box12112_27_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram153_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56351635382b372a152b8326532b1328132613251322130))).map Grid.toRows)
private def box12112_27_gram154_run0 : Option (Grid 12) := box12112_27_gram154_run0Rows.map Grid.ofRows
private theorem box12112_27_gram154_run0_eq : (box12112_27_gram153_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56351635382b372a152b8326532b1328132613251322130)) = box12112_27_gram154_run0 := by decide +kernel

private theorem box12112_27_gram154_run : box12112_27_gram153_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b873b56351635382b372a152b8326532b1328132613251322130) = box12112_27_gram154_run0 :=
  box12112_27_gram154_run0_eq

def box12112_27_gram154 : Tree 12 := .close 16 0x51baa1b8a8b5b873b56351635382b372a152b8326532b1328132613251322130
private theorem box12112_27_gram154_checked : box12112_27_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram154_run (by decide +kernel)

private def box12112_27_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram153_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130))).map Grid.toRows)
private def box12112_27_gram155_run0 : Option (Grid 12) := box12112_27_gram155_run0Rows.map Grid.ofRows
private theorem box12112_27_gram155_run0_eq : (box12112_27_gram153_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130)) = box12112_27_gram155_run0 := by decide +kernel

private theorem box12112_27_gram155_run : box12112_27_gram153_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130) = box12112_27_gram155_run0 :=
  box12112_27_gram155_run0_eq

def box12112_27_gram155 : Tree 12 := .close 9 0xb1a5a1949182a152b532b132813251322130
private theorem box12112_27_gram155_checked : box12112_27_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram155_run (by decide +kernel)

def box12112_27_gram153 : Tree 12 := .split 17 0xa253a3b5a385a8b5b873b372b832b532b263b37292867283b26381635382b3728632 2 3 (34420791643567) box12112_27_gram154 box12112_27_gram155
private theorem box12112_27_gram153_checked : box12112_27_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram153_run box12112_27_gram153_left_eq box12112_27_gram153_right_eq box12112_27_gram154_checked box12112_27_gram155_checked

private def box12112_27_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram152_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b532b432b1324310a8b5a265a6b3b873b263a253b372b832b5324031a3b5a385b563b2635163b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132))).map Grid.toRows)
private def box12112_27_gram156_run0 : Option (Grid 12) := box12112_27_gram156_run0Rows.map Grid.ofRows
private theorem box12112_27_gram156_run0_eq : (box12112_27_gram152_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b532b432b1324310a8b5a265a6b3b873b263a253b372b832b5324031a3b5a385b563b2635163b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132)) = box12112_27_gram156_run0 := by decide +kernel

private def box12112_27_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram156_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a4a182b532b432b1324310))).map Grid.toRows)
private def box12112_27_gram156_run32 : Option (Grid 12) := box12112_27_gram156_run32Rows.map Grid.ofRows
private theorem box12112_27_gram156_run32_eq : (box12112_27_gram156_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a4a182b532b432b1324310)) = box12112_27_gram156_run32 := by decide +kernel

private theorem box12112_27_gram156_run : box12112_27_gram152_right.bind (run row12112Orientation.signs 41 0x51baa1b8a8b5b1a4a182b532b432b1324310a8b5a265a6b3b873b263a253b372b832b5324031a3b5a385b563b2635163b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132) = box12112_27_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a8b5b1a4a182b532b432b1324310a8b5a265a6b3b873b263a253b372b832b5324031a3b5a385b563b2635163b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132 box12112_27_gram156_run0_eq (box12112_27_gram156_run32_eq)

def box12112_27_gram156 : Tree 12 := .close 41 0x51baa1b8a8b5b1a4a182b532b432b1324310a8b5a265a6b3b873b263a253b372b832b5324031a3b5a385b563b2635163b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132
private theorem box12112_27_gram156_checked : box12112_27_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram152_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram156_run (by decide +kernel)

def box12112_27_gram152 : Tree 12 := .split 12 0xb263b372b263b372b263b37293629286b276b16586327632 2 8 (-129109500293379) box12112_27_gram153 box12112_27_gram156
private theorem box12112_27_gram152_checked : box12112_27_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram152_run box12112_27_gram152_left_eq box12112_27_gram152_right_eq box12112_27_gram153_checked box12112_27_gram156_checked

def box12112_27_gram146 : Tree 12 := .split 7 0x4210728381638652653261322130 3 6 (-38353278161707) box12112_27_gram147 box12112_27_gram152
private theorem box12112_27_gram146_checked : box12112_27_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram146_run box12112_27_gram146_left_eq box12112_27_gram146_right_eq box12112_27_gram147_checked box12112_27_gram152_checked

private def box12112_27_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram145_right.bind (run row12112Orientation.signs 4 0x71327283b2632130))).map Grid.toRows)
private def box12112_27_gram157_run0 : Option (Grid 12) := box12112_27_gram157_run0Rows.map Grid.ofRows
private theorem box12112_27_gram157_run0_eq : (box12112_27_gram145_right.bind (run row12112Orientation.signs 4 0x71327283b2632130)) = box12112_27_gram157_run0 := by decide +kernel

private theorem box12112_27_gram157_run : box12112_27_gram145_right.bind (run row12112Orientation.signs 4 0x71327283b2632130) = box12112_27_gram157_run0 :=
  box12112_27_gram157_run0_eq

private def box12112_27_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram157_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram157_left : Option (Grid 12) := box12112_27_gram157_leftRows.map Grid.ofRows
private theorem box12112_27_gram157_left_eq : splitChild? row12112Orientation.signs box12112_27_gram157_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram157_left := by decide +kernel

private def box12112_27_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram157_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram157_right : Option (Grid 12) := box12112_27_gram157_rightRows.map Grid.ofRows
private theorem box12112_27_gram157_right_eq : splitChild? row12112Orientation.signs box12112_27_gram157_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram157_right := by decide +kernel

private def box12112_27_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram157_left.bind (run row12112Orientation.signs 5 0x81638632927186737632))).map Grid.toRows)
private def box12112_27_gram158_run0 : Option (Grid 12) := box12112_27_gram158_run0Rows.map Grid.ofRows
private theorem box12112_27_gram158_run0_eq : (box12112_27_gram157_left.bind (run row12112Orientation.signs 5 0x81638632927186737632)) = box12112_27_gram158_run0 := by decide +kernel

private theorem box12112_27_gram158_run : box12112_27_gram157_left.bind (run row12112Orientation.signs 5 0x81638632927186737632) = box12112_27_gram158_run0 :=
  box12112_27_gram158_run0_eq

private def box12112_27_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram158_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram158_left : Option (Grid 12) := box12112_27_gram158_leftRows.map Grid.ofRows
private theorem box12112_27_gram158_left_eq : splitChild? row12112Orientation.signs box12112_27_gram158_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram158_left := by decide +kernel

private def box12112_27_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram158_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram158_right : Option (Grid 12) := box12112_27_gram158_rightRows.map Grid.ofRows
private theorem box12112_27_gram158_right_eq : splitChild? row12112Orientation.signs box12112_27_gram158_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram158_right := by decide +kernel

private def box12112_27_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram158_left.bind (run row12112Orientation.signs 14 0x98628632829686928632829692639362927192867283918286328132))).map Grid.toRows)
private def box12112_27_gram159_run0 : Option (Grid 12) := box12112_27_gram159_run0Rows.map Grid.ofRows
private theorem box12112_27_gram159_run0_eq : (box12112_27_gram158_left.bind (run row12112Orientation.signs 14 0x98628632829686928632829692639362927192867283918286328132)) = box12112_27_gram159_run0 := by decide +kernel

private theorem box12112_27_gram159_run : box12112_27_gram158_left.bind (run row12112Orientation.signs 14 0x98628632829686928632829692639362927192867283918286328132) = box12112_27_gram159_run0 :=
  box12112_27_gram159_run0_eq

def box12112_27_gram159 : Tree 12 := .close 14 0x98628632829686928632829692639362927192867283918286328132
private theorem box12112_27_gram159_checked : box12112_27_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram159_run (by decide +kernel)

private def box12112_27_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram158_right.bind (run row12112Orientation.signs 32 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a194b263a982b372a821a285a194b263a982b3729271a821a251a194b263b3729172653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_27_gram160_run0 : Option (Grid 12) := box12112_27_gram160_run0Rows.map Grid.ofRows
private theorem box12112_27_gram160_run0_eq : (box12112_27_gram158_right.bind (run row12112Orientation.signs 32 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a194b263a982b372a821a285a194b263a982b3729271a821a251a194b263b3729172653251329286b27676837283538286328132)) = box12112_27_gram160_run0 := by decide +kernel

private def box12112_27_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram160_run0.bind (run row12112Orientation.signs 16 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285))).map Grid.toRows)
private def box12112_27_gram160_run32 : Option (Grid 12) := box12112_27_gram160_run32Rows.map Grid.ofRows
private theorem box12112_27_gram160_run32_eq : (box12112_27_gram160_run0.bind (run row12112Orientation.signs 16 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285)) = box12112_27_gram160_run32 := by decide +kernel

private theorem box12112_27_gram160_run : box12112_27_gram158_right.bind (run row12112Orientation.signs 48 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a194b263a982b372a821a285a194b263a982b3729271a821a251a194b263b3729172653251329286b27676837283538286328132) = box12112_27_gram160_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a194b263a982b372a821a285a194b263a982b3729271a821a251a194b263b3729172653251329286b27676837283538286328132 box12112_27_gram160_run0_eq (box12112_27_gram160_run32_eq)

def box12112_27_gram160 : Tree 12 := .close 48 0x32a5a365a6b3a2b3a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a194b263a982b372a821a285a194b263a982b3729271a821a251a194b263b3729172653251329286b27676837283538286328132
private theorem box12112_27_gram160_checked : box12112_27_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram160_run (by decide +kernel)

def box12112_27_gram158 : Tree 12 := .split 5 0x81638632927186737632 2 8 (-129109500293379) box12112_27_gram159 box12112_27_gram160
private theorem box12112_27_gram158_checked : box12112_27_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram158_run box12112_27_gram158_left_eq box12112_27_gram158_right_eq box12112_27_gram159_checked box12112_27_gram160_checked

private def box12112_27_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram157_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132))).map Grid.toRows)
private def box12112_27_gram161_run0 : Option (Grid 12) := box12112_27_gram161_run0Rows.map Grid.ofRows
private theorem box12112_27_gram161_run0_eq : (box12112_27_gram157_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132)) = box12112_27_gram161_run0 := by decide +kernel

private theorem box12112_27_gram161_run : box12112_27_gram157_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132) = box12112_27_gram161_run0 :=
  box12112_27_gram161_run0_eq

private def box12112_27_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram161_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram161_left : Option (Grid 12) := box12112_27_gram161_leftRows.map Grid.ofRows
private theorem box12112_27_gram161_left_eq : splitChild? row12112Orientation.signs box12112_27_gram161_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram161_left := by decide +kernel

private def box12112_27_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram161_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram161_right : Option (Grid 12) := box12112_27_gram161_rightRows.map Grid.ofRows
private theorem box12112_27_gram161_right_eq : splitChild? row12112Orientation.signs box12112_27_gram161_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram161_right := by decide +kernel

private def box12112_27_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram161_left.bind (run row12112Orientation.signs 5 0xa1949172928672838632))).map Grid.toRows)
private def box12112_27_gram162_run0 : Option (Grid 12) := box12112_27_gram162_run0Rows.map Grid.ofRows
private theorem box12112_27_gram162_run0_eq : (box12112_27_gram161_left.bind (run row12112Orientation.signs 5 0xa1949172928672838632)) = box12112_27_gram162_run0 := by decide +kernel

private theorem box12112_27_gram162_run : box12112_27_gram161_left.bind (run row12112Orientation.signs 5 0xa1949172928672838632) = box12112_27_gram162_run0 :=
  box12112_27_gram162_run0_eq

private def box12112_27_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram162_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram162_left : Option (Grid 12) := box12112_27_gram162_leftRows.map Grid.ofRows
private theorem box12112_27_gram162_left_eq : splitChild? row12112Orientation.signs box12112_27_gram162_run0 0 0 2 3 (46802205454293) false = box12112_27_gram162_left := by decide +kernel

private def box12112_27_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram162_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram162_right : Option (Grid 12) := box12112_27_gram162_rightRows.map Grid.ofRows
private theorem box12112_27_gram162_right_eq : splitChild? row12112Orientation.signs box12112_27_gram162_run0 0 0 2 3 (46802205454293) true = box12112_27_gram162_right := by decide +kernel

private def box12112_27_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram162_left.bind (run row12112Orientation.signs 15 0x61b7b1a5b563b372b1727632653271325132b27676837283538286322130))).map Grid.toRows)
private def box12112_27_gram163_run0 : Option (Grid 12) := box12112_27_gram163_run0Rows.map Grid.ofRows
private theorem box12112_27_gram163_run0_eq : (box12112_27_gram162_left.bind (run row12112Orientation.signs 15 0x61b7b1a5b563b372b1727632653271325132b27676837283538286322130)) = box12112_27_gram163_run0 := by decide +kernel

private theorem box12112_27_gram163_run : box12112_27_gram162_left.bind (run row12112Orientation.signs 15 0x61b7b1a5b563b372b1727632653271325132b27676837283538286322130) = box12112_27_gram163_run0 :=
  box12112_27_gram163_run0_eq

def box12112_27_gram163 : Tree 12 := .close 15 0x61b7b1a5b563b372b1727632653271325132b27676837283538286322130
private theorem box12112_27_gram163_checked : box12112_27_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram163_run (by decide +kernel)

private def box12112_27_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram162_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927161988196928691839362863281327132613292712130))).map Grid.toRows)
private def box12112_27_gram164_run0 : Option (Grid 12) := box12112_27_gram164_run0Rows.map Grid.ofRows
private theorem box12112_27_gram164_run0_eq : (box12112_27_gram162_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927161988196928691839362863281327132613292712130)) = box12112_27_gram164_run0 := by decide +kernel

private theorem box12112_27_gram164_run : box12112_27_gram162_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927161988196928691839362863281327132613292712130) = box12112_27_gram164_run0 :=
  box12112_27_gram164_run0_eq

def box12112_27_gram164 : Tree 12 := .close 17 0x61846483869284914391927161988196928691839362863281327132613292712130
private theorem box12112_27_gram164_checked : box12112_27_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram164_run (by decide +kernel)

def box12112_27_gram162 : Tree 12 := .split 5 0xa1949172928672838632 2 3 (46802205454293) box12112_27_gram163 box12112_27_gram164
private theorem box12112_27_gram162_checked : box12112_27_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram162_run box12112_27_gram162_left_eq box12112_27_gram162_right_eq box12112_27_gram163_checked box12112_27_gram164_checked

private def box12112_27_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram161_right.bind (run row12112Orientation.signs 32 0xb1a5a182b132a25151baa8b5b1a5a285b873b563b263a182b372b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_27_gram165_run0 : Option (Grid 12) := box12112_27_gram165_run0Rows.map Grid.ofRows
private theorem box12112_27_gram165_run0_eq : (box12112_27_gram161_right.bind (run row12112Orientation.signs 32 0xb1a5a182b132a25151baa8b5b1a5a285b873b563b263a182b372b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b27676837283538286328132)) = box12112_27_gram165_run0 := by decide +kernel

private def box12112_27_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram165_run0.bind (run row12112Orientation.signs 4 0xb1a5a182b132a251))).map Grid.toRows)
private def box12112_27_gram165_run32 : Option (Grid 12) := box12112_27_gram165_run32Rows.map Grid.ofRows
private theorem box12112_27_gram165_run32_eq : (box12112_27_gram165_run0.bind (run row12112Orientation.signs 4 0xb1a5a182b132a251)) = box12112_27_gram165_run32 := by decide +kernel

private theorem box12112_27_gram165_run : box12112_27_gram161_right.bind (run row12112Orientation.signs 36 0xb1a5a182b132a25151baa8b5b1a5a285b873b563b263a182b372b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b27676837283538286328132) = box12112_27_gram165_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a182b132a25151baa8b5b1a5a285b873b563b263a182b372b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b27676837283538286328132 box12112_27_gram165_run0_eq (box12112_27_gram165_run32_eq)

def box12112_27_gram165 : Tree 12 := .close 36 0xb1a5a182b132a25151baa8b5b1a5a285b873b563b263a182b372b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b27676837283538286328132
private theorem box12112_27_gram165_checked : box12112_27_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram165_run (by decide +kernel)

def box12112_27_gram161 : Tree 12 := .split 5 0x8163b165865265326132 2 8 (-129109500293379) box12112_27_gram162 box12112_27_gram165
private theorem box12112_27_gram161_checked : box12112_27_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram161_run box12112_27_gram161_left_eq box12112_27_gram161_right_eq box12112_27_gram162_checked box12112_27_gram165_checked

def box12112_27_gram157 : Tree 12 := .split 4 0x71327283b2632130 3 6 (-38353278161707) box12112_27_gram158 box12112_27_gram161
private theorem box12112_27_gram157_checked : box12112_27_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram157_run box12112_27_gram157_left_eq box12112_27_gram157_right_eq box12112_27_gram158_checked box12112_27_gram161_checked

def box12112_27_gram145 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram146 box12112_27_gram157
theorem box12112_27_gram145_checked : box12112_27_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram145_run box12112_27_gram145_left_eq box12112_27_gram145_right_eq box12112_27_gram146_checked box12112_27_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
