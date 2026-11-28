module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram1936_run : box27686_30_gram1935_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1935_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1935_left

private def box27686_30_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1935_left 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1936_left : Option (Grid 12) := box27686_30_gram1936_leftRows.map Grid.ofRows
private theorem box27686_30_gram1936_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1935_left 0 0 1 7 (-40828986136859) false = box27686_30_gram1936_left := by decide +kernel

private def box27686_30_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1935_left 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1936_right : Option (Grid 12) := box27686_30_gram1936_rightRows.map Grid.ofRows
private theorem box27686_30_gram1936_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1935_left 0 0 1 7 (-40828986136859) true = box27686_30_gram1936_right := by decide +kernel

private def box27686_30_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1936_left.bind (run row27686Orientation.signs 5 0x547143a775a1a471a371))).map Grid.toRows)
private def box27686_30_gram1937_run0 : Option (Grid 12) := box27686_30_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1937_run0_eq : (box27686_30_gram1936_left.bind (run row27686Orientation.signs 5 0x547143a775a1a471a371)) = box27686_30_gram1937_run0 := by decide +kernel

private theorem box27686_30_gram1937_run : box27686_30_gram1936_left.bind (run row27686Orientation.signs 5 0x547143a775a1a471a371) = box27686_30_gram1937_run0 :=
  box27686_30_gram1937_run0_eq

private def box27686_30_gram1937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1937_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1937_left : Option (Grid 12) := box27686_30_gram1937_leftRows.map Grid.ofRows
private theorem box27686_30_gram1937_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1937_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1937_left := by decide +kernel

private def box27686_30_gram1937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1937_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1937_right : Option (Grid 12) := box27686_30_gram1937_rightRows.map Grid.ofRows
private theorem box27686_30_gram1937_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1937_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1937_right := by decide +kernel

private def box27686_30_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1937_left.bind (run row27686Orientation.signs 17 0x9840637284a0217380737653637253414031327087a38493a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram1938_run0 : Option (Grid 12) := box27686_30_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1938_run0_eq : (box27686_30_gram1937_left.bind (run row27686Orientation.signs 17 0x9840637284a0217380737653637253414031327087a38493a073a371537143717031)) = box27686_30_gram1938_run0 := by decide +kernel

private theorem box27686_30_gram1938_run : box27686_30_gram1937_left.bind (run row27686Orientation.signs 17 0x9840637284a0217380737653637253414031327087a38493a073a371537143717031) = box27686_30_gram1938_run0 :=
  box27686_30_gram1938_run0_eq

private def box27686_30_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1938_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram1938_left : Option (Grid 12) := box27686_30_gram1938_leftRows.map Grid.ofRows
private theorem box27686_30_gram1938_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1938_run0 0 0 1 10 (102854215098939) false = box27686_30_gram1938_left := by decide +kernel

private def box27686_30_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1938_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram1938_right : Option (Grid 12) := box27686_30_gram1938_rightRows.map Grid.ofRows
private theorem box27686_30_gram1938_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1938_run0 0 0 1 10 (102854215098939) true = box27686_30_gram1938_right := by decide +kernel

private def box27686_30_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1938_left.bind (run row27686Orientation.signs 32 0x90a8a09898b696758073873286718261762186b996b896756175967186717621617598a39783827387a195417621a94061a598a38193a65376539143635253714031a94043a75273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1939_run0 : Option (Grid 12) := box27686_30_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1939_run0_eq : (box27686_30_gram1938_left.bind (run row27686Orientation.signs 32 0x90a8a09898b696758073873286718261762186b996b896756175967186717621617598a39783827387a195417621a94061a598a38193a65376539143635253714031a94043a75273a07375a154a1a471a371)) = box27686_30_gram1939_run0 := by decide +kernel

private def box27686_30_gram1939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1939_run0.bind (run row27686Orientation.signs 9 0x90a8a09898b6967580738732867182617621))).map Grid.toRows)
private def box27686_30_gram1939_run32 : Option (Grid 12) := box27686_30_gram1939_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1939_run32_eq : (box27686_30_gram1939_run0.bind (run row27686Orientation.signs 9 0x90a8a09898b6967580738732867182617621)) = box27686_30_gram1939_run32 := by decide +kernel

private theorem box27686_30_gram1939_run : box27686_30_gram1938_left.bind (run row27686Orientation.signs 41 0x90a8a09898b696758073873286718261762186b996b896756175967186717621617598a39783827387a195417621a94061a598a38193a65376539143635253714031a94043a75273a07375a154a1a471a371) = box27686_30_gram1939_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x90a8a09898b696758073873286718261762186b996b896756175967186717621617598a39783827387a195417621a94061a598a38193a65376539143635253714031a94043a75273a07375a154a1a471a371 box27686_30_gram1939_run0_eq (box27686_30_gram1939_run32_eq)

def box27686_30_gram1939 : Tree 12 := .close 41 0x90a8a09898b696758073873286718261762186b996b896756175967186717621617598a39783827387a195417621a94061a598a38193a65376539143635253714031a94043a75273a07375a154a1a471a371
private theorem box27686_30_gram1939_checked : box27686_30_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1938_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1939_run (by decide +kernel)

private def box27686_30_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1938_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b896756175967186717621617598a38073975387a195417621a94061a5819397838273a6537653914363525371403143a75273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1940_run0 : Option (Grid 12) := box27686_30_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1940_run0_eq : (box27686_30_gram1938_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b896756175967186717621617598a38073975387a195417621a94061a5819397838273a6537653914363525371403143a75273a07375a154a1a471a371)) = box27686_30_gram1940_run0 := by decide +kernel

private def box27686_30_gram1940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1940_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608186718261))).map Grid.toRows)
private def box27686_30_gram1940_run32 : Option (Grid 12) := box27686_30_gram1940_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1940_run32_eq : (box27686_30_gram1940_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608186718261)) = box27686_30_gram1940_run32 := by decide +kernel

private theorem box27686_30_gram1940_run : box27686_30_gram1938_right.bind (run row27686Orientation.signs 39 0x608280726072768160818671826186b996b896756175967186717621617598a38073975387a195417621a94061a5819397838273a6537653914363525371403143a75273a07375a154a1a471a371) = box27686_30_gram1940_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x608280726072768160818671826186b996b896756175967186717621617598a38073975387a195417621a94061a5819397838273a6537653914363525371403143a75273a07375a154a1a471a371 box27686_30_gram1940_run0_eq (box27686_30_gram1940_run32_eq)

def box27686_30_gram1940 : Tree 12 := .close 39 0x608280726072768160818671826186b996b896756175967186717621617598a38073975387a195417621a94061a5819397838273a6537653914363525371403143a75273a07375a154a1a471a371
private theorem box27686_30_gram1940_checked : box27686_30_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1938_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1940_run (by decide +kernel)

def box27686_30_gram1938 : Tree 12 := .split 17 0x9840637284a0217380737653637253414031327087a38493a073a371537143717031 1 10 (102854215098939) box27686_30_gram1939 box27686_30_gram1940
private theorem box27686_30_gram1938_checked : box27686_30_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1937_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1938_run box27686_30_gram1938_left_eq box27686_30_gram1938_right_eq box27686_30_gram1939_checked box27686_30_gram1940_checked

private def box27686_30_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1937_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram1941_run0 : Option (Grid 12) := box27686_30_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1941_run0_eq : (box27686_30_gram1937_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031)) = box27686_30_gram1941_run0 := by decide +kernel

private theorem box27686_30_gram1941_run : box27686_30_gram1937_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031) = box27686_30_gram1941_run0 :=
  box27686_30_gram1941_run0_eq

private def box27686_30_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1941_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram1941_left : Option (Grid 12) := box27686_30_gram1941_leftRows.map Grid.ofRows
private theorem box27686_30_gram1941_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1941_run0 0 0 1 10 (102854215098939) false = box27686_30_gram1941_left := by decide +kernel

private def box27686_30_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1941_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram1941_right : Option (Grid 12) := box27686_30_gram1941_rightRows.map Grid.ofRows
private theorem box27686_30_gram1941_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1941_run0 0 0 1 10 (102854215098939) true = box27686_30_gram1941_right := by decide +kernel

private def box27686_30_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1941_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b89675617596718621762161757621984061a5a65376536352954184a082a0849381939783827352738073914353714031984043a787a3a07375a184a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1942_run0 : Option (Grid 12) := box27686_30_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1942_run0_eq : (box27686_30_gram1941_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b89675617596718621762161757621984061a5a65376536352954184a082a0849381939783827352738073914353714031984043a787a3a07375a184a154a1a471a371)) = box27686_30_gram1942_run0 := by decide +kernel

private def box27686_30_gram1942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1942_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762186b996b89675))).map Grid.toRows)
private def box27686_30_gram1942_run32 : Option (Grid 12) := box27686_30_gram1942_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1942_run32_eq : (box27686_30_gram1942_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762186b996b89675)) = box27686_30_gram1942_run32 := by decide +kernel

private theorem box27686_30_gram1942_run : box27686_30_gram1941_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967563758671762186b996b89675617596718621762161757621984061a5a65376536352954184a082a0849381939783827352738073914353714031984043a787a3a07375a184a154a1a471a371) = box27686_30_gram1942_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967563758671762186b996b89675617596718621762161757621984061a5a65376536352954184a082a0849381939783827352738073914353714031984043a787a3a07375a184a154a1a471a371 box27686_30_gram1942_run0_eq (box27686_30_gram1942_run32_eq)

def box27686_30_gram1942 : Tree 12 := .close 43 0x63b996b8b39898b6967563758671762186b996b89675617596718621762161757621984061a5a65376536352954184a082a0849381939783827352738073914353714031984043a787a3a07375a184a154a1a471a371
private theorem box27686_30_gram1942_checked : box27686_30_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1941_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1942_run (by decide +kernel)

private def box27686_30_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1941_right.bind (run row27686Orientation.signs 32 0x409898b6807396718671762186b996b896756175978386217621617598a39541762184a0a94061a581938273a6537653914363525371403143a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1943_run0 : Option (Grid 12) := box27686_30_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1943_run0_eq : (box27686_30_gram1941_right.bind (run row27686Orientation.signs 32 0x409898b6807396718671762186b996b896756175978386217621617598a39541762184a0a94061a581938273a6537653914363525371403143a787a35273a07375a154a182a1a471a371)) = box27686_30_gram1943_run0 := by decide +kernel

private def box27686_30_gram1943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1943_run0.bind (run row27686Orientation.signs 5 0x409898b6807396718671))).map Grid.toRows)
private def box27686_30_gram1943_run32 : Option (Grid 12) := box27686_30_gram1943_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1943_run32_eq : (box27686_30_gram1943_run0.bind (run row27686Orientation.signs 5 0x409898b6807396718671)) = box27686_30_gram1943_run32 := by decide +kernel

private theorem box27686_30_gram1943_run : box27686_30_gram1941_right.bind (run row27686Orientation.signs 37 0x409898b6807396718671762186b996b896756175978386217621617598a39541762184a0a94061a581938273a6537653914363525371403143a787a35273a07375a154a182a1a471a371) = box27686_30_gram1943_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b6807396718671762186b996b896756175978386217621617598a39541762184a0a94061a581938273a6537653914363525371403143a787a35273a07375a154a182a1a471a371 box27686_30_gram1943_run0_eq (box27686_30_gram1943_run32_eq)

def box27686_30_gram1943 : Tree 12 := .close 37 0x409898b6807396718671762186b996b896756175978386217621617598a39541762184a0a94061a581938273a6537653914363525371403143a787a35273a07375a154a182a1a471a371
private theorem box27686_30_gram1943_checked : box27686_30_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1941_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1943_run (by decide +kernel)

def box27686_30_gram1941 : Tree 12 := .split 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031 1 10 (102854215098939) box27686_30_gram1942 box27686_30_gram1943
private theorem box27686_30_gram1941_checked : box27686_30_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1937_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1941_run box27686_30_gram1941_left_eq box27686_30_gram1941_right_eq box27686_30_gram1942_checked box27686_30_gram1943_checked

def box27686_30_gram1937 : Tree 12 := .split 5 0x547143a775a1a471a371 3 7 (86332350202833) box27686_30_gram1938 box27686_30_gram1941
private theorem box27686_30_gram1937_checked : box27686_30_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1936_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1937_run box27686_30_gram1937_left_eq box27686_30_gram1937_right_eq box27686_30_gram1938_checked box27686_30_gram1941_checked

private def box27686_30_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1936_right.bind (run row27686Orientation.signs 4 0x5471765175a17031))).map Grid.toRows)
private def box27686_30_gram1944_run0 : Option (Grid 12) := box27686_30_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1944_run0_eq : (box27686_30_gram1936_right.bind (run row27686Orientation.signs 4 0x5471765175a17031)) = box27686_30_gram1944_run0 := by decide +kernel

private theorem box27686_30_gram1944_run : box27686_30_gram1936_right.bind (run row27686Orientation.signs 4 0x5471765175a17031) = box27686_30_gram1944_run0 :=
  box27686_30_gram1944_run0_eq

private def box27686_30_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1944_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1944_left : Option (Grid 12) := box27686_30_gram1944_leftRows.map Grid.ofRows
private theorem box27686_30_gram1944_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1944_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1944_left := by decide +kernel

private def box27686_30_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1944_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1944_right : Option (Grid 12) := box27686_30_gram1944_rightRows.map Grid.ofRows
private theorem box27686_30_gram1944_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1944_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1944_right := by decide +kernel

private def box27686_30_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1944_left.bind (run row27686Orientation.signs 16 0x8173635287a152738173217340515031327050736372a07287a1537170313270))).map Grid.toRows)
private def box27686_30_gram1945_run0 : Option (Grid 12) := box27686_30_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1945_run0_eq : (box27686_30_gram1944_left.bind (run row27686Orientation.signs 16 0x8173635287a152738173217340515031327050736372a07287a1537170313270)) = box27686_30_gram1945_run0 := by decide +kernel

private theorem box27686_30_gram1945_run : box27686_30_gram1944_left.bind (run row27686Orientation.signs 16 0x8173635287a152738173217340515031327050736372a07287a1537170313270) = box27686_30_gram1945_run0 :=
  box27686_30_gram1945_run0_eq

private def box27686_30_gram1945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1945_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram1945_left : Option (Grid 12) := box27686_30_gram1945_leftRows.map Grid.ofRows
private theorem box27686_30_gram1945_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1945_run0 0 0 1 10 (102854215098939) false = box27686_30_gram1945_left := by decide +kernel

private def box27686_30_gram1945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1945_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram1945_right : Option (Grid 12) := box27686_30_gram1945_rightRows.map Grid.ofRows
private theorem box27686_30_gram1945_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1945_run0 0 0 1 10 (102854215098939) true = box27686_30_gram1945_right := by decide +kernel

private def box27686_30_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1945_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b861759783817386717621984061758073975387a184a14051954150317621617581735073914387a15371762184a084a743a761a58173a0738073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1946_run0 : Option (Grid 12) := box27686_30_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1946_run0_eq : (box27686_30_gram1945_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b861759783817386717621984061758073975387a184a14051954150317621617581735073914387a15371762184a084a743a761a58173a0738073a653765387a175a154a1a471a371)) = box27686_30_gram1946_run0 := by decide +kernel

private def box27686_30_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1946_run0.bind (run row27686Orientation.signs 21 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b86175978381738671))).map Grid.toRows)
private def box27686_30_gram1946_run32 : Option (Grid 12) := box27686_30_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1946_run32_eq : (box27686_30_gram1946_run0.bind (run row27686Orientation.signs 21 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b86175978381738671)) = box27686_30_gram1946_run32 := by decide +kernel

private theorem box27686_30_gram1946_run : box27686_30_gram1945_left.bind (run row27686Orientation.signs 53 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b861759783817386717621984061758073975387a184a14051954150317621617581735073914387a15371762184a084a743a761a58173a0738073a653765387a175a154a1a471a371) = box27686_30_gram1946_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b861759783817386717621984061758073975387a184a14051954150317621617581735073914387a15371762184a084a743a761a58173a0738073a653765387a175a154a1a471a371 box27686_30_gram1946_run0_eq (box27686_30_gram1946_run32_eq)

def box27686_30_gram1946 : Tree 12 := .close 53 0x70627681608186b996b898b66175984086b996b898b687a184a196718671762196b861759783817386717621984061758073975387a184a14051954150317621617581735073914387a15371762184a084a743a761a58173a0738073a653765387a175a154a1a471a371
private theorem box27686_30_gram1946_checked : box27686_30_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1945_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1946_run (by decide +kernel)

private def box27686_30_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1945_right.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a084a743a761a58173a07380735073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1947_run0 : Option (Grid 12) := box27686_30_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1947_run0_eq : (box27686_30_gram1945_right.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a084a743a761a58173a07380735073a653765387a175a154a1a471a371)) = box27686_30_gram1947_run0 := by decide +kernel

private def box27686_30_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1947_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a1))).map Grid.toRows)
private def box27686_30_gram1947_run32 : Option (Grid 12) := box27686_30_gram1947_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1947_run32_eq : (box27686_30_gram1947_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a1)) = box27686_30_gram1947_run32 := by decide +kernel

private def box27686_30_gram1947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1947_run32.bind (run row27686Orientation.signs 3 0x608280726072))).map Grid.toRows)
private def box27686_30_gram1947_run64 : Option (Grid 12) := box27686_30_gram1947_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1947_run64_eq : (box27686_30_gram1947_run32.bind (run row27686Orientation.signs 3 0x608280726072)) = box27686_30_gram1947_run64 := by decide +kernel

private theorem box27686_30_gram1947_run : box27686_30_gram1945_right.bind (run row27686Orientation.signs 67 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a084a743a761a58173a07380735073a653765387a175a154a1a471a371) = box27686_30_gram1947_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a084a743a761a58173a07380735073a653765387a175a154a1a471a371 box27686_30_gram1947_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a1 box27686_30_gram1947_run32_eq (box27686_30_gram1947_run64_eq))

def box27686_30_gram1947 : Tree 12 := .close 67 0x608280726072706287a176816081826186b996b898b661758273967186717621984096b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a084a743a761a58173a07380735073a653765387a175a154a1a471a371
private theorem box27686_30_gram1947_checked : box27686_30_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1945_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1947_run (by decide +kernel)

def box27686_30_gram1945 : Tree 12 := .split 16 0x8173635287a152738173217340515031327050736372a07287a1537170313270 1 10 (102854215098939) box27686_30_gram1946 box27686_30_gram1947
private theorem box27686_30_gram1945_checked : box27686_30_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1944_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1945_run box27686_30_gram1945_left_eq box27686_30_gram1945_right_eq box27686_30_gram1946_checked box27686_30_gram1947_checked

private def box27686_30_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1944_right.bind (run row27686Orientation.signs 7 0x217363723270a072847153717031))).map Grid.toRows)
private def box27686_30_gram1948_run0 : Option (Grid 12) := box27686_30_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1948_run0_eq : (box27686_30_gram1944_right.bind (run row27686Orientation.signs 7 0x217363723270a072847153717031)) = box27686_30_gram1948_run0 := by decide +kernel

private theorem box27686_30_gram1948_run : box27686_30_gram1944_right.bind (run row27686Orientation.signs 7 0x217363723270a072847153717031) = box27686_30_gram1948_run0 :=
  box27686_30_gram1948_run0_eq

private def box27686_30_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1948_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram1948_left : Option (Grid 12) := box27686_30_gram1948_leftRows.map Grid.ofRows
private theorem box27686_30_gram1948_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1948_run0 0 0 1 10 (102854215098939) false = box27686_30_gram1948_left := by decide +kernel

private def box27686_30_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1948_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram1948_right : Option (Grid 12) := box27686_30_gram1948_rightRows.map Grid.ofRows
private theorem box27686_30_gram1948_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1948_run0 0 0 1 10 (102854215098939) true = box27686_30_gram1948_right := by decide +kernel

private def box27686_30_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1948_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a0617597838173807387a176219830617581738073975387a1405195415031762161a581735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1949_run0 : Option (Grid 12) := box27686_30_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1949_run0_eq : (box27686_30_gram1948_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a0617597838173807387a176219830617581738073975387a1405195415031762161a581735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371)) = box27686_30_gram1949_run0 := by decide +kernel

private def box27686_30_gram1949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1949_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a061759783))).map Grid.toRows)
private def box27686_30_gram1949_run32 : Option (Grid 12) := box27686_30_gram1949_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1949_run32_eq : (box27686_30_gram1949_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a061759783)) = box27686_30_gram1949_run32 := by decide +kernel

private theorem box27686_30_gram1949_run : box27686_30_gram1948_left.bind (run row27686Orientation.signs 55 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a0617597838173807387a176219830617581738073975387a1405195415031762161a581735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371) = box27686_30_gram1949_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a0617597838173807387a176219830617581738073975387a1405195415031762161a581735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371 box27686_30_gram1949_run0_eq (box27686_30_gram1949_run32_eq)

def box27686_30_gram1949 : Tree 12 := .close 55 0x70627681608186b996b898b686b996b898b6967186717621984096b86175807387a184a18671762184a0617597838173807387a176219830617581738073975387a1405195415031762161a581735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371
private theorem box27686_30_gram1949_checked : box27686_30_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1948_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1949_run (by decide +kernel)

private def box27686_30_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1948_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a184a1867176219840617581738073975387a1405195415031762184a061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1950_run0 : Option (Grid 12) := box27686_30_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1950_run0_eq : (box27686_30_gram1948_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a184a1867176219840617581738073975387a1405195415031762184a061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371)) = box27686_30_gram1950_run0 := by decide +kernel

private def box27686_30_gram1950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1950_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a1))).map Grid.toRows)
private def box27686_30_gram1950_run32 : Option (Grid 12) := box27686_30_gram1950_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1950_run32_eq : (box27686_30_gram1950_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a1)) = box27686_30_gram1950_run32 := by decide +kernel

private theorem box27686_30_gram1950_run : box27686_30_gram1948_right.bind (run row27686Orientation.signs 54 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a184a1867176219840617581738073975387a1405195415031762184a061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371) = box27686_30_gram1950_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a184a1867176219840617581738073975387a1405195415031762184a061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371 box27686_30_gram1950_run0_eq (box27686_30_gram1950_run32_eq)

def box27686_30_gram1950 : Tree 12 := .close 54 0x70627681608186b996b898b696718671762186b996b898b66175967186717621984096b861759783817387a184a1867176219840617581738073975387a1405195415031762184a061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371
private theorem box27686_30_gram1950_checked : box27686_30_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1948_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1950_run (by decide +kernel)

def box27686_30_gram1948 : Tree 12 := .split 7 0x217363723270a072847153717031 1 10 (102854215098939) box27686_30_gram1949 box27686_30_gram1950
private theorem box27686_30_gram1948_checked : box27686_30_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1944_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1948_run box27686_30_gram1948_left_eq box27686_30_gram1948_right_eq box27686_30_gram1949_checked box27686_30_gram1950_checked

def box27686_30_gram1944 : Tree 12 := .split 4 0x5471765175a17031 3 7 (86332350202833) box27686_30_gram1945 box27686_30_gram1948
private theorem box27686_30_gram1944_checked : box27686_30_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1936_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1944_run box27686_30_gram1944_left_eq box27686_30_gram1944_right_eq box27686_30_gram1945_checked box27686_30_gram1948_checked

def box27686_30_gram1936 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram1937 box27686_30_gram1944
theorem box27686_30_gram1936_checked : box27686_30_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1935_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1936_run box27686_30_gram1936_left_eq box27686_30_gram1936_right_eq box27686_30_gram1937_checked box27686_30_gram1944_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
