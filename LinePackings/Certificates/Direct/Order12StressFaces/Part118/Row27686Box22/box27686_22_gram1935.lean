module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1773_right.bind (run row27686Orientation.signs 14 0x32102130321054a121303210a17575a3754132a7a27354a1a471a351))).map Grid.toRows)
private def box27686_22_gram1935_run0 : Option (Grid 12) := box27686_22_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1935_run0_eq : (box27686_22_gram1773_right.bind (run row27686Orientation.signs 14 0x32102130321054a121303210a17575a3754132a7a27354a1a471a351)) = box27686_22_gram1935_run0 := by decide +kernel

private theorem box27686_22_gram1935_run : box27686_22_gram1773_right.bind (run row27686Orientation.signs 14 0x32102130321054a121303210a17575a3754132a7a27354a1a471a351) = box27686_22_gram1935_run0 :=
  box27686_22_gram1935_run0_eq

private def box27686_22_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1935_run0 0 0 3 7 (89527927366841) false).map Grid.toRows)
private def box27686_22_gram1935_left : Option (Grid 12) := box27686_22_gram1935_leftRows.map Grid.ofRows
private theorem box27686_22_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1935_run0 0 0 3 7 (89527927366841) false = box27686_22_gram1935_left := by decide +kernel

private def box27686_22_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1935_run0 0 0 3 7 (89527927366841) true).map Grid.toRows)
private def box27686_22_gram1935_right : Option (Grid 12) := box27686_22_gram1935_rightRows.map Grid.ofRows
private theorem box27686_22_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1935_run0 0 0 3 7 (89527927366841) true = box27686_22_gram1935_right := by decide +kernel

private def box27686_22_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1935_left.bind (run row27686Orientation.signs 2 0xa03171a5))).map Grid.toRows)
private def box27686_22_gram1936_run0 : Option (Grid 12) := box27686_22_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1936_run0_eq : (box27686_22_gram1935_left.bind (run row27686Orientation.signs 2 0xa03171a5)) = box27686_22_gram1936_run0 := by decide +kernel

private theorem box27686_22_gram1936_run : box27686_22_gram1935_left.bind (run row27686Orientation.signs 2 0xa03171a5) = box27686_22_gram1936_run0 :=
  box27686_22_gram1936_run0_eq

private def box27686_22_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1936_run0 0 0 1 7 (-50092525408178) false).map Grid.toRows)
private def box27686_22_gram1936_left : Option (Grid 12) := box27686_22_gram1936_leftRows.map Grid.ofRows
private theorem box27686_22_gram1936_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1936_run0 0 0 1 7 (-50092525408178) false = box27686_22_gram1936_left := by decide +kernel

private def box27686_22_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1936_run0 0 0 1 7 (-50092525408178) true).map Grid.toRows)
private def box27686_22_gram1936_right : Option (Grid 12) := box27686_22_gram1936_rightRows.map Grid.ofRows
private theorem box27686_22_gram1936_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1936_run0 0 0 1 7 (-50092525408178) true = box27686_22_gram1936_right := by decide +kernel

private theorem box27686_22_gram1937_run : box27686_22_gram1936_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1936_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1936_left

private def box27686_22_gram1937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1936_left 0 0 1 10 (177032231935776) false).map Grid.toRows)
private def box27686_22_gram1937_left : Option (Grid 12) := box27686_22_gram1937_leftRows.map Grid.ofRows
private theorem box27686_22_gram1937_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1936_left 0 0 1 10 (177032231935776) false = box27686_22_gram1937_left := by decide +kernel

private def box27686_22_gram1937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1936_left 0 0 1 10 (177032231935776) true).map Grid.toRows)
private def box27686_22_gram1937_right : Option (Grid 12) := box27686_22_gram1937_rightRows.map Grid.ofRows
private theorem box27686_22_gram1937_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1936_left 0 0 1 10 (177032231935776) true = box27686_22_gram1937_right := by decide +kernel

private def box27686_22_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1937_left.bind (run row27686Orientation.signs 4 0x7051507370a275a1))).map Grid.toRows)
private def box27686_22_gram1938_run0 : Option (Grid 12) := box27686_22_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1938_run0_eq : (box27686_22_gram1937_left.bind (run row27686Orientation.signs 4 0x7051507370a275a1)) = box27686_22_gram1938_run0 := by decide +kernel

private theorem box27686_22_gram1938_run : box27686_22_gram1937_left.bind (run row27686Orientation.signs 4 0x7051507370a275a1) = box27686_22_gram1938_run0 :=
  box27686_22_gram1938_run0_eq

private def box27686_22_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1938_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1938_left : Option (Grid 12) := box27686_22_gram1938_leftRows.map Grid.ofRows
private theorem box27686_22_gram1938_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1938_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1938_left := by decide +kernel

private def box27686_22_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1938_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1938_right : Option (Grid 12) := box27686_22_gram1938_rightRows.map Grid.ofRows
private theorem box27686_22_gram1938_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1938_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1938_right := by decide +kernel

private def box27686_22_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1938_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_22_gram1939_run0 : Option (Grid 12) := box27686_22_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1939_run0_eq : (box27686_22_gram1938_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_22_gram1939_run0 := by decide +kernel

private theorem box27686_22_gram1939_run : box27686_22_gram1938_left.bind (run row27686Orientation.signs 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_22_gram1939_run0 :=
  box27686_22_gram1939_run0_eq

def box27686_22_gram1939 : Tree 12 := .close 25 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_22_gram1939_checked : box27686_22_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1938_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1939_run (by decide +kernel)

private def box27686_22_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1938_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321021a7a2733271a351213032a7a273a37153713270))).map Grid.toRows)
private def box27686_22_gram1940_run0 : Option (Grid 12) := box27686_22_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1940_run0_eq : (box27686_22_gram1938_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321021a7a2733271a351213032a7a273a37153713270)) = box27686_22_gram1940_run0 := by decide +kernel

private theorem box27686_22_gram1940_run : box27686_22_gram1938_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a3212130321021a7a2733271a351213032a7a273a37153713270) = box27686_22_gram1940_run0 :=
  box27686_22_gram1940_run0_eq

def box27686_22_gram1940 : Tree 12 := .close 17 0x321032a721a7a273a3212130321021a7a2733271a351213032a7a273a37153713270
private theorem box27686_22_gram1940_checked : box27686_22_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1938_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1940_run (by decide +kernel)

def box27686_22_gram1938 : Tree 12 := .split 4 0x7051507370a275a1 3 7 (77677080496701) box27686_22_gram1939 box27686_22_gram1940
private theorem box27686_22_gram1938_checked : box27686_22_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1937_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1938_run box27686_22_gram1938_left_eq box27686_22_gram1938_right_eq box27686_22_gram1939_checked box27686_22_gram1940_checked

private def box27686_22_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1937_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1941_run0 : Option (Grid 12) := box27686_22_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1941_run0_eq : (box27686_22_gram1937_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1941_run0 := by decide +kernel

private theorem box27686_22_gram1941_run : box27686_22_gram1937_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1941_run0 :=
  box27686_22_gram1941_run0_eq

def box27686_22_gram1941 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1941_checked : box27686_22_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1937_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1941_run (by decide +kernel)

def box27686_22_gram1937 : Tree 12 := .split 0 0x0 1 10 (177032231935776) box27686_22_gram1938 box27686_22_gram1941
private theorem box27686_22_gram1937_checked : box27686_22_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1936_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1937_run box27686_22_gram1937_left_eq box27686_22_gram1937_right_eq box27686_22_gram1938_checked box27686_22_gram1941_checked

private def box27686_22_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1936_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a37132a02130321032a721a771a575a3a273a072a3717031))).map Grid.toRows)
private def box27686_22_gram1942_run0 : Option (Grid 12) := box27686_22_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1942_run0_eq : (box27686_22_gram1936_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a37132a02130321032a721a771a575a3a273a072a3717031)) = box27686_22_gram1942_run0 := by decide +kernel

private theorem box27686_22_gram1942_run : box27686_22_gram1936_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a37132a02130321032a721a771a575a3a273a072a3717031) = box27686_22_gram1942_run0 :=
  box27686_22_gram1942_run0_eq

def box27686_22_gram1942 : Tree 12 := .close 16 0x321032a721a7a273a37132a02130321032a721a771a575a3a273a072a3717031
private theorem box27686_22_gram1942_checked : box27686_22_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1936_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1942_run (by decide +kernel)

def box27686_22_gram1936 : Tree 12 := .split 2 0xa03171a5 1 7 (-50092525408178) box27686_22_gram1937 box27686_22_gram1942
private theorem box27686_22_gram1936_checked : box27686_22_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1935_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1936_run box27686_22_gram1936_left_eq box27686_22_gram1936_right_eq box27686_22_gram1937_checked box27686_22_gram1942_checked

private def box27686_22_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1935_right.bind (run row27686Orientation.signs 32 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a27354a1a3515341213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_22_gram1943_run0 : Option (Grid 12) := box27686_22_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1943_run0_eq : (box27686_22_gram1935_right.bind (run row27686Orientation.signs 32 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a27354a1a3515341213043a732a7a17575a3a273)) = box27686_22_gram1943_run0 := by decide +kernel

private def box27686_22_gram1943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1943_run0.bind (run row27686Orientation.signs 32 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7))).map Grid.toRows)
private def box27686_22_gram1943_run32 : Option (Grid 12) := box27686_22_gram1943_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1943_run32_eq : (box27686_22_gram1943_run0.bind (run row27686Orientation.signs 32 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7)) = box27686_22_gram1943_run32 := by decide +kernel

private def box27686_22_gram1943_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1943_run32.bind (run row27686Orientation.signs 19 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a351))).map Grid.toRows)
private def box27686_22_gram1943_run64 : Option (Grid 12) := box27686_22_gram1943_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1943_run64_eq : (box27686_22_gram1943_run32.bind (run row27686Orientation.signs 19 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a351)) = box27686_22_gram1943_run64 := by decide +kernel

private theorem box27686_22_gram1943_run : box27686_22_gram1935_right.bind (run row27686Orientation.signs 83 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a27354a1a3515341213043a732a7a17575a3a273) = box27686_22_gram1943_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a27354a1a3515341213043a732a7a17575a3a273 box27686_22_gram1943_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7 box27686_22_gram1943_run32_eq (box27686_22_gram1943_run64_eq))

private def box27686_22_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1943_run64 0 0 1 7 (-50385626075891) false).map Grid.toRows)
private def box27686_22_gram1943_left : Option (Grid 12) := box27686_22_gram1943_leftRows.map Grid.ofRows
private theorem box27686_22_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1943_run64 0 0 1 7 (-50385626075891) false = box27686_22_gram1943_left := by decide +kernel

private def box27686_22_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1943_run64 0 0 1 7 (-50385626075891) true).map Grid.toRows)
private def box27686_22_gram1943_right : Option (Grid 12) := box27686_22_gram1943_rightRows.map Grid.ofRows
private theorem box27686_22_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1943_run64 0 0 1 7 (-50385626075891) true = box27686_22_gram1943_right := by decide +kernel

private def box27686_22_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1943_left.bind (run row27686Orientation.signs 19 0xa072a032a25170515231a321a02150212130321032a721a7a17575a3a273a351532121303210))).map Grid.toRows)
private def box27686_22_gram1944_run0 : Option (Grid 12) := box27686_22_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1944_run0_eq : (box27686_22_gram1943_left.bind (run row27686Orientation.signs 19 0xa072a032a25170515231a321a02150212130321032a721a7a17575a3a273a351532121303210)) = box27686_22_gram1944_run0 := by decide +kernel

private theorem box27686_22_gram1944_run : box27686_22_gram1943_left.bind (run row27686Orientation.signs 19 0xa072a032a25170515231a321a02150212130321032a721a7a17575a3a273a351532121303210) = box27686_22_gram1944_run0 :=
  box27686_22_gram1944_run0_eq

def box27686_22_gram1944 : Tree 12 := .close 19 0xa072a032a25170515231a321a02150212130321032a721a7a17575a3a273a351532121303210
private theorem box27686_22_gram1944_checked : box27686_22_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1943_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1944_run (by decide +kernel)

private def box27686_22_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1943_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_22_gram1945_run0 : Option (Grid 12) := box27686_22_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1945_run0_eq : (box27686_22_gram1943_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_22_gram1945_run0 := by decide +kernel

private theorem box27686_22_gram1945_run : box27686_22_gram1943_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_22_gram1945_run0 :=
  box27686_22_gram1945_run0_eq

def box27686_22_gram1945 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_22_gram1945_checked : box27686_22_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1943_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1945_run (by decide +kernel)

def box27686_22_gram1943 : Tree 12 := .split 83 0x32a721a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a2735273a35153412130321032a775a3a27354a1a3515341213043a732a7a17575a3a273 1 7 (-50385626075891) box27686_22_gram1944 box27686_22_gram1945
private theorem box27686_22_gram1943_checked : box27686_22_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1935_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1943_run box27686_22_gram1943_left_eq box27686_22_gram1943_right_eq box27686_22_gram1944_checked box27686_22_gram1945_checked

def box27686_22_gram1935 : Tree 12 := .split 14 0x32102130321054a121303210a17575a3754132a7a27354a1a471a351 3 7 (89527927366841) box27686_22_gram1936 box27686_22_gram1943
theorem box27686_22_gram1935_checked : box27686_22_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1773_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1935_run box27686_22_gram1935_left_eq box27686_22_gram1935_right_eq box27686_22_gram1936_checked box27686_22_gram1943_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
