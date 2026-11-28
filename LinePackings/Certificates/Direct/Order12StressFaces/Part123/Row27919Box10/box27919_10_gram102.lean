module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram101_left.bind (run row27919Orientation.signs 20 0x70323210978321303210852150219870213032109783827380739753213032102130827132717031))).map Grid.toRows)
private def box27919_10_gram102_run0 : Option (Grid 12) := box27919_10_gram102_run0Rows.map Grid.ofRows
private theorem box27919_10_gram102_run0_eq : (box27919_10_gram101_left.bind (run row27919Orientation.signs 20 0x70323210978321303210852150219870213032109783827380739753213032102130827132717031)) = box27919_10_gram102_run0 := by decide +kernel

private theorem box27919_10_gram102_run : box27919_10_gram101_left.bind (run row27919Orientation.signs 20 0x70323210978321303210852150219870213032109783827380739753213032102130827132717031) = box27919_10_gram102_run0 :=
  box27919_10_gram102_run0_eq

private def box27919_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram102_run0 0 0 3 7 (81732581130038) false).map Grid.toRows)
private def box27919_10_gram102_left : Option (Grid 12) := box27919_10_gram102_leftRows.map Grid.ofRows
private theorem box27919_10_gram102_left_eq : splitChild? row27919Orientation.signs box27919_10_gram102_run0 0 0 3 7 (81732581130038) false = box27919_10_gram102_left := by decide +kernel

private def box27919_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram102_run0 0 0 3 7 (81732581130038) true).map Grid.toRows)
private def box27919_10_gram102_right : Option (Grid 12) := box27919_10_gram102_rightRows.map Grid.ofRows
private theorem box27919_10_gram102_right_eq : splitChild? row27919Orientation.signs box27919_10_gram102_run0 0 0 3 7 (81732581130038) true = box27919_10_gram102_right := by decide +kernel

private def box27919_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram102_left.bind (run row27919Orientation.signs 14 0x97839873857353219870435052879783857382739073807370319870))).map Grid.toRows)
private def box27919_10_gram103_run0 : Option (Grid 12) := box27919_10_gram103_run0Rows.map Grid.ofRows
private theorem box27919_10_gram103_run0_eq : (box27919_10_gram102_left.bind (run row27919Orientation.signs 14 0x97839873857353219870435052879783857382739073807370319870)) = box27919_10_gram103_run0 := by decide +kernel

private theorem box27919_10_gram103_run : box27919_10_gram102_left.bind (run row27919Orientation.signs 14 0x97839873857353219870435052879783857382739073807370319870) = box27919_10_gram103_run0 :=
  box27919_10_gram103_run0_eq

private def box27919_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram103_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27919_10_gram103_left : Option (Grid 12) := box27919_10_gram103_leftRows.map Grid.ofRows
private theorem box27919_10_gram103_left_eq : splitChild? row27919Orientation.signs box27919_10_gram103_run0 0 0 1 7 (-103645249932293) false = box27919_10_gram103_left := by decide +kernel

private def box27919_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram103_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27919_10_gram103_right : Option (Grid 12) := box27919_10_gram103_rightRows.map Grid.ofRows
private theorem box27919_10_gram103_right_eq : splitChild? row27919Orientation.signs box27919_10_gram103_run0 0 0 1 7 (-103645249932293) true = box27919_10_gram103_right := by decide +kernel

private def box27919_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram103_left.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b281847142518541b3215321213063203210528785738273507360528132b281847185415321213032105287b175827391738173217350738132b78154714371827132717031))).map Grid.toRows)
private def box27919_10_gram104_run0 : Option (Grid 12) := box27919_10_gram104_run0Rows.map Grid.ofRows
private theorem box27919_10_gram104_run0_eq : (box27919_10_gram103_left.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b281847142518541b3215321213063203210528785738273507360528132b281847185415321213032105287b175827391738173217350738132b78154714371827132717031)) = box27919_10_gram104_run0 := by decide +kernel

private def box27919_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram104_run0.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b28184714251))).map Grid.toRows)
private def box27919_10_gram104_run32 : Option (Grid 12) := box27919_10_gram104_run32Rows.map Grid.ofRows
private theorem box27919_10_gram104_run32_eq : (box27919_10_gram104_run0.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b28184714251)) = box27919_10_gram104_run32 := by decide +kernel

private def box27919_10_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram104_run32.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a194967385738273975394539253))).map Grid.toRows)
private def box27919_10_gram104_run64 : Option (Grid 12) := box27919_10_gram104_run64Rows.map Grid.ofRows
private theorem box27919_10_gram104_run64_eq : (box27919_10_gram104_run32.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a194967385738273975394539253)) = box27919_10_gram104_run64 := by decide +kernel

private def box27919_10_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram104_run64.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a57496738573))).map Grid.toRows)
private def box27919_10_gram104_run96 : Option (Grid 12) := box27919_10_gram104_run96Rows.map Grid.ofRows
private theorem box27919_10_gram104_run96_eq : (box27919_10_gram104_run64.bind (run row27919Orientation.signs 32 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a57496738573)) = box27919_10_gram104_run96 := by decide +kernel

private def box27919_10_gram104_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram104_run96.bind (run row27919Orientation.signs 8 0xa174a793a192a372a1626152a790a740))).map Grid.toRows)
private def box27919_10_gram104_run128 : Option (Grid 12) := box27919_10_gram104_run128Rows.map Grid.ofRows
private theorem box27919_10_gram104_run128_eq : (box27919_10_gram104_run96.bind (run row27919Orientation.signs 8 0xa174a793a192a372a1626152a790a740)) = box27919_10_gram104_run128 := by decide +kernel

private theorem box27919_10_gram104_run : box27919_10_gram103_left.bind (run row27919Orientation.signs 136 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b281847142518541b3215321213063203210528785738273507360528132b281847185415321213032105287b175827391738173217350738132b78154714371827132717031) = box27919_10_gram104_run128 :=
  run_from_eq row27919Orientation.signs 32 104 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b281847142518541b3215321213063203210528785738273507360528132b281847185415321213032105287b175827391738173217350738132b78154714371827132717031 box27919_10_gram104_run0_eq (run_from_eq row27919Orientation.signs 32 72 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b28184714251 box27919_10_gram104_run32_eq (run_from_eq row27919Orientation.signs 32 40 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a194967385738273975394539253 box27919_10_gram104_run64_eq (run_from_eq row27919Orientation.signs 32 8 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a57496738573 box27919_10_gram104_run96_eq (box27919_10_gram104_run128_eq))))

def box27919_10_gram104 : Tree 12 := .close 136 0xa174a793a192a372a1626152a790a740a2b692b6a395a29590739253a5434372a562a362a062ba4297326032a291b281425140315321213063203210a3b963b9528792b6b475b175a194a5749673857382736073945365b2b392ba42a742763291328132a291b781b28142518541b32153212130321063b9528792b6b785b475b175a1949673857382739753945392534372b1529152763281327032b781b281847142518541532121306320321063b9b3875287b785928385738273965365b26352b152605276428132b281847142518541b3215321213063203210528785738273507360528132b281847185415321213032105287b175827391738173217350738132b78154714371827132717031
private theorem box27919_10_gram104_checked : box27919_10_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram103_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram104_run (by decide +kernel)

private def box27919_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram103_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_10_gram105_run0 : Option (Grid 12) := box27919_10_gram105_run0Rows.map Grid.ofRows
private theorem box27919_10_gram105_run0_eq : (box27919_10_gram103_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_10_gram105_run0 := by decide +kernel

private theorem box27919_10_gram105_run : box27919_10_gram103_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_10_gram105_run0 :=
  box27919_10_gram105_run0_eq

private def box27919_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram105_run0 0 0 3 7 (75999894903459) false).map Grid.toRows)
private def box27919_10_gram105_left : Option (Grid 12) := box27919_10_gram105_leftRows.map Grid.ofRows
private theorem box27919_10_gram105_left_eq : splitChild? row27919Orientation.signs box27919_10_gram105_run0 0 0 3 7 (75999894903459) false = box27919_10_gram105_left := by decide +kernel

private def box27919_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram105_run0 0 0 3 7 (75999894903459) true).map Grid.toRows)
private def box27919_10_gram105_right : Option (Grid 12) := box27919_10_gram105_rightRows.map Grid.ofRows
private theorem box27919_10_gram105_right_eq : splitChild? row27919Orientation.signs box27919_10_gram105_run0 0 0 3 7 (75999894903459) true = box27919_10_gram105_right := by decide +kernel

private def box27919_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram105_left.bind (run row27919Orientation.signs 5 0x52878573534197834371))).map Grid.toRows)
private def box27919_10_gram106_run0 : Option (Grid 12) := box27919_10_gram106_run0Rows.map Grid.ofRows
private theorem box27919_10_gram106_run0_eq : (box27919_10_gram105_left.bind (run row27919Orientation.signs 5 0x52878573534197834371)) = box27919_10_gram106_run0 := by decide +kernel

private theorem box27919_10_gram106_run : box27919_10_gram105_left.bind (run row27919Orientation.signs 5 0x52878573534197834371) = box27919_10_gram106_run0 :=
  box27919_10_gram106_run0_eq

private def box27919_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram106_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27919_10_gram106_left : Option (Grid 12) := box27919_10_gram106_leftRows.map Grid.ofRows
private theorem box27919_10_gram106_left_eq : splitChild? row27919Orientation.signs box27919_10_gram106_run0 0 0 1 7 (-97985283427433) false = box27919_10_gram106_left := by decide +kernel

private def box27919_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram106_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27919_10_gram106_right : Option (Grid 12) := box27919_10_gram106_rightRows.map Grid.ofRows
private theorem box27919_10_gram106_right_eq : splitChild? row27919Orientation.signs box27919_10_gram106_run0 0 0 1 7 (-97985283427433) true = box27919_10_gram106_right := by decide +kernel

private def box27919_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram106_left.bind (run row27919Orientation.signs 32 0x217552a4a574a274a754a793a593a35242714251a590a740213032105287a395a095857390739753a543a0626052a291a5415341a0414031502121305287a394a194857391735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_10_gram107_run0 : Option (Grid 12) := box27919_10_gram107_run0Rows.map Grid.ofRows
private theorem box27919_10_gram107_run0_eq : (box27919_10_gram106_left.bind (run row27919Orientation.signs 32 0x217552a4a574a274a754a793a593a35242714251a590a740213032105287a395a095857390739753a543a0626052a291a5415341a0414031502121305287a394a194857391735073975394539253547153714371827132717031)) = box27919_10_gram107_run0 := by decide +kernel

private def box27919_10_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram107_run0.bind (run row27919Orientation.signs 13 0x217552a4a574a274a754a793a593a35242714251a590a7402130))).map Grid.toRows)
private def box27919_10_gram107_run32 : Option (Grid 12) := box27919_10_gram107_run32Rows.map Grid.ofRows
private theorem box27919_10_gram107_run32_eq : (box27919_10_gram107_run0.bind (run row27919Orientation.signs 13 0x217552a4a574a274a754a793a593a35242714251a590a7402130)) = box27919_10_gram107_run32 := by decide +kernel

private theorem box27919_10_gram107_run : box27919_10_gram106_left.bind (run row27919Orientation.signs 45 0x217552a4a574a274a754a793a593a35242714251a590a740213032105287a395a095857390739753a543a0626052a291a5415341a0414031502121305287a394a194857391735073975394539253547153714371827132717031) = box27919_10_gram107_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x217552a4a574a274a754a793a593a35242714251a590a740213032105287a395a095857390739753a543a0626052a291a5415341a0414031502121305287a394a194857391735073975394539253547153714371827132717031 box27919_10_gram107_run0_eq (box27919_10_gram107_run32_eq)

def box27919_10_gram107 : Tree 12 := .close 45 0x217552a4a574a274a754a793a593a35242714251a590a740213032105287a395a095857390739753a543a0626052a291a5415341a0414031502121305287a394a194857391735073975394539253547153714371827132717031
private theorem box27919_10_gram107_checked : box27919_10_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram107_run (by decide +kernel)

private def box27919_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram106_right.bind (run row27919Orientation.signs 25 0x52a992a5a295a5939253a543a3525287a395a5748573a543a791a54153413270a394a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram108_run0 : Option (Grid 12) := box27919_10_gram108_run0Rows.map Grid.ofRows
private theorem box27919_10_gram108_run0_eq : (box27919_10_gram106_right.bind (run row27919Orientation.signs 25 0x52a992a5a295a5939253a543a3525287a395a5748573a543a791a54153413270a394a1949173975394535471537143717031)) = box27919_10_gram108_run0 := by decide +kernel

private theorem box27919_10_gram108_run : box27919_10_gram106_right.bind (run row27919Orientation.signs 25 0x52a992a5a295a5939253a543a3525287a395a5748573a543a791a54153413270a394a1949173975394535471537143717031) = box27919_10_gram108_run0 :=
  box27919_10_gram108_run0_eq

def box27919_10_gram108 : Tree 12 := .close 25 0x52a992a5a295a5939253a543a3525287a395a5748573a543a791a54153413270a394a1949173975394535471537143717031
private theorem box27919_10_gram108_checked : box27919_10_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram108_run (by decide +kernel)

def box27919_10_gram106 : Tree 12 := .split 5 0x52878573534197834371 1 7 (-97985283427433) box27919_10_gram107 box27919_10_gram108
private theorem box27919_10_gram106_checked : box27919_10_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram105_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram106_run box27919_10_gram106_left_eq box27919_10_gram106_right_eq box27919_10_gram107_checked box27919_10_gram108_checked

private def box27919_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram105_right.bind (run row27919Orientation.signs 6 0x321021303210213097833271))).map Grid.toRows)
private def box27919_10_gram109_run0 : Option (Grid 12) := box27919_10_gram109_run0Rows.map Grid.ofRows
private theorem box27919_10_gram109_run0_eq : (box27919_10_gram105_right.bind (run row27919Orientation.signs 6 0x321021303210213097833271)) = box27919_10_gram109_run0 := by decide +kernel

private theorem box27919_10_gram109_run : box27919_10_gram105_right.bind (run row27919Orientation.signs 6 0x321021303210213097833271) = box27919_10_gram109_run0 :=
  box27919_10_gram109_run0_eq

private def box27919_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram109_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27919_10_gram109_left : Option (Grid 12) := box27919_10_gram109_leftRows.map Grid.ofRows
private theorem box27919_10_gram109_left_eq : splitChild? row27919Orientation.signs box27919_10_gram109_run0 0 0 1 7 (-97985283427433) false = box27919_10_gram109_left := by decide +kernel

private def box27919_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram109_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27919_10_gram109_right : Option (Grid 12) := box27919_10_gram109_rightRows.map Grid.ofRows
private theorem box27919_10_gram109_right_eq : splitChild? row27919Orientation.signs box27919_10_gram109_run0 0 0 1 7 (-97985283427433) true = box27919_10_gram109_right := by decide +kernel

private def box27919_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram109_left.bind (run row27919Orientation.signs 32 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b28184715271427142515341a041403121306320a8b9b175a394a19492839873827391738173907380739753945363526052b7815471537143718271527132717031))).map Grid.toRows)
private def box27919_10_gram110_run0 : Option (Grid 12) := box27919_10_gram110_run0Rows.map Grid.ofRows
private theorem box27919_10_gram110_run0_eq : (box27919_10_gram109_left.bind (run row27919Orientation.signs 32 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b28184715271427142515341a041403121306320a8b9b175a394a19492839873827391738173907380739753945363526052b7815471537143718271527132717031)) = box27919_10_gram110_run0 := by decide +kernel

private def box27919_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram110_run0.bind (run row27919Orientation.signs 32 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b281))).map Grid.toRows)
private def box27919_10_gram110_run32 : Option (Grid 12) := box27919_10_gram110_run32Rows.map Grid.ofRows
private theorem box27919_10_gram110_run32_eq : (box27919_10_gram110_run0.bind (run row27919Orientation.signs 32 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b281)) = box27919_10_gram110_run32 := by decide +kernel

private def box27919_10_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram110_run32.bind (run row27919Orientation.signs 10 0xb162b152b281b261618060a961a8a095b175a584))).map Grid.toRows)
private def box27919_10_gram110_run64 : Option (Grid 12) := box27919_10_gram110_run64Rows.map Grid.ofRows
private theorem box27919_10_gram110_run64_eq : (box27919_10_gram110_run32.bind (run row27919Orientation.signs 10 0xb162b152b281b261618060a961a8a095b175a584)) = box27919_10_gram110_run64 := by decide +kernel

private theorem box27919_10_gram110_run : box27919_10_gram109_left.bind (run row27919Orientation.signs 74 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b28184715271427142515341a041403121306320a8b9b175a394a19492839873827391738173907380739753945363526052b7815471537143718271527132717031) = box27919_10_gram110_run64 :=
  run_from_eq row27919Orientation.signs 32 42 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b28184715271427142515341a041403121306320a8b9b175a394a19492839873827391738173907380739753945363526052b7815471537143718271527132717031 box27919_10_gram110_run0_eq (run_from_eq row27919Orientation.signs 32 10 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b281 box27919_10_gram110_run32_eq (box27919_10_gram110_run64_eq))

def box27919_10_gram110 : Tree 12 := .close 74 0xb162b152b281b261618060a961a8a095b175a584a184a08482739073a543a062a35261527032a291b781213096203210a8b9528792b6ba86a1946084a574857396539453a54365b2b152a842a742a791a291b28184715271427142515341a041403121306320a8b9b175a394a19492839873827391738173907380739753945363526052b7815471537143718271527132717031
private theorem box27919_10_gram110_checked : box27919_10_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram110_run (by decide +kernel)

private def box27919_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram109_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a590a395a095a543a062a391a291a04152876084a574a1748573a791847153414031a19491738173907380739753945392535471537143717031))).map Grid.toRows)
private def box27919_10_gram111_run0 : Option (Grid 12) := box27919_10_gram111_run0Rows.map Grid.ofRows
private theorem box27919_10_gram111_run0_eq : (box27919_10_gram109_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a590a395a095a543a062a391a291a04152876084a574a1748573a791847153414031a19491738173907380739753945392535471537143717031)) = box27919_10_gram111_run0 := by decide +kernel

private def box27919_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram111_run0.bind (run row27919Orientation.signs 2 0x32a5a395))).map Grid.toRows)
private def box27919_10_gram111_run32 : Option (Grid 12) := box27919_10_gram111_run32Rows.map Grid.ofRows
private theorem box27919_10_gram111_run32_eq : (box27919_10_gram111_run0.bind (run row27919Orientation.signs 2 0x32a5a395)) = box27919_10_gram111_run32 := by decide +kernel

private theorem box27919_10_gram111_run : box27919_10_gram109_right.bind (run row27919Orientation.signs 34 0x32a5a395a593a543a352a590a395a095a543a062a391a291a04152876084a574a1748573a791847153414031a19491738173907380739753945392535471537143717031) = box27919_10_gram111_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x32a5a395a593a543a352a590a395a095a543a062a391a291a04152876084a574a1748573a791847153414031a19491738173907380739753945392535471537143717031 box27919_10_gram111_run0_eq (box27919_10_gram111_run32_eq)

def box27919_10_gram111 : Tree 12 := .close 34 0x32a5a395a593a543a352a590a395a095a543a062a391a291a04152876084a574a1748573a791847153414031a19491738173907380739753945392535471537143717031
private theorem box27919_10_gram111_checked : box27919_10_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram111_run (by decide +kernel)

def box27919_10_gram109 : Tree 12 := .split 6 0x321021303210213097833271 1 7 (-97985283427433) box27919_10_gram110 box27919_10_gram111
private theorem box27919_10_gram109_checked : box27919_10_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram105_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram109_run box27919_10_gram109_left_eq box27919_10_gram109_right_eq box27919_10_gram110_checked box27919_10_gram111_checked

def box27919_10_gram105 : Tree 12 := .split 1 0x5471 3 7 (75999894903459) box27919_10_gram106 box27919_10_gram109
private theorem box27919_10_gram105_checked : box27919_10_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram105_run box27919_10_gram105_left_eq box27919_10_gram105_right_eq box27919_10_gram106_checked box27919_10_gram109_checked

def box27919_10_gram103 : Tree 12 := .split 14 0x97839873857353219870435052879783857382739073807370319870 1 7 (-103645249932293) box27919_10_gram104 box27919_10_gram105
private theorem box27919_10_gram103_checked : box27919_10_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram102_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram103_run box27919_10_gram103_left_eq box27919_10_gram103_right_eq box27919_10_gram104_checked box27919_10_gram105_checked

private def box27919_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram102_right.bind (run row27919Orientation.signs 15 0x321070324251213032105471213032102130321097838273213032719870))).map Grid.toRows)
private def box27919_10_gram112_run0 : Option (Grid 12) := box27919_10_gram112_run0Rows.map Grid.ofRows
private theorem box27919_10_gram112_run0_eq : (box27919_10_gram102_right.bind (run row27919Orientation.signs 15 0x321070324251213032105471213032102130321097838273213032719870)) = box27919_10_gram112_run0 := by decide +kernel

private theorem box27919_10_gram112_run : box27919_10_gram102_right.bind (run row27919Orientation.signs 15 0x321070324251213032105471213032102130321097838273213032719870) = box27919_10_gram112_run0 :=
  box27919_10_gram112_run0_eq

private def box27919_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram112_run0 0 0 1 7 (-101961684679403) false).map Grid.toRows)
private def box27919_10_gram112_left : Option (Grid 12) := box27919_10_gram112_leftRows.map Grid.ofRows
private theorem box27919_10_gram112_left_eq : splitChild? row27919Orientation.signs box27919_10_gram112_run0 0 0 1 7 (-101961684679403) false = box27919_10_gram112_left := by decide +kernel

private def box27919_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram112_run0 0 0 1 7 (-101961684679403) true).map Grid.toRows)
private def box27919_10_gram112_right : Option (Grid 12) := box27919_10_gram112_rightRows.map Grid.ofRows
private theorem box27919_10_gram112_right_eq : splitChild? row27919Orientation.signs box27919_10_gram112_run0 0 0 1 7 (-101961684679403) true = box27919_10_gram112_right := by decide +kernel

private def box27919_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram112_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_10_gram113_run0 : Option (Grid 12) := box27919_10_gram113_run0Rows.map Grid.ofRows
private theorem box27919_10_gram113_run0_eq : (box27919_10_gram112_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_10_gram113_run0 := by decide +kernel

private theorem box27919_10_gram113_run : box27919_10_gram112_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_10_gram113_run0 :=
  box27919_10_gram113_run0_eq

def box27919_10_gram113 : Tree 12 := .close 1 0x3271
private theorem box27919_10_gram113_checked : box27919_10_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram113_run (by decide +kernel)

private def box27919_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram112_right.bind (run row27919Orientation.signs 18 0x967076216173632060529073507397539253403153216152764243715271427170314350))).map Grid.toRows)
private def box27919_10_gram114_run0 : Option (Grid 12) := box27919_10_gram114_run0Rows.map Grid.ofRows
private theorem box27919_10_gram114_run0_eq : (box27919_10_gram112_right.bind (run row27919Orientation.signs 18 0x967076216173632060529073507397539253403153216152764243715271427170314350)) = box27919_10_gram114_run0 := by decide +kernel

private theorem box27919_10_gram114_run : box27919_10_gram112_right.bind (run row27919Orientation.signs 18 0x967076216173632060529073507397539253403153216152764243715271427170314350) = box27919_10_gram114_run0 :=
  box27919_10_gram114_run0_eq

private def box27919_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram114_run0 0 0 3 7 (87465267356617) false).map Grid.toRows)
private def box27919_10_gram114_left : Option (Grid 12) := box27919_10_gram114_leftRows.map Grid.ofRows
private theorem box27919_10_gram114_left_eq : splitChild? row27919Orientation.signs box27919_10_gram114_run0 0 0 3 7 (87465267356617) false = box27919_10_gram114_left := by decide +kernel

private def box27919_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram114_run0 0 0 3 7 (87465267356617) true).map Grid.toRows)
private def box27919_10_gram114_right : Option (Grid 12) := box27919_10_gram114_rightRows.map Grid.ofRows
private theorem box27919_10_gram114_right_eq : splitChild? row27919Orientation.signs box27919_10_gram114_run0 0 0 3 7 (87465267356617) true = box27919_10_gram114_right := by decide +kernel

private def box27919_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram114_left.bind (run row27919Orientation.signs 18 0x21b66182b281b1756184b78164a984719470962060979783928398738273817390737031))).map Grid.toRows)
private def box27919_10_gram115_run0 : Option (Grid 12) := box27919_10_gram115_run0Rows.map Grid.ofRows
private theorem box27919_10_gram115_run0_eq : (box27919_10_gram114_left.bind (run row27919Orientation.signs 18 0x21b66182b281b1756184b78164a984719470962060979783928398738273817390737031)) = box27919_10_gram115_run0 := by decide +kernel

private theorem box27919_10_gram115_run : box27919_10_gram114_left.bind (run row27919Orientation.signs 18 0x21b66182b281b1756184b78164a984719470962060979783928398738273817390737031) = box27919_10_gram115_run0 :=
  box27919_10_gram115_run0_eq

def box27919_10_gram115 : Tree 12 := .close 18 0x21b66182b281b1756184b78164a984719470962060979783928398738273817390737031
private theorem box27919_10_gram115_checked : box27919_10_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram115_run (by decide +kernel)

private def box27919_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram114_right.bind (run row27919Orientation.signs 20 0x81626152813252716180213032106097978398738273617321739073807397538132703232717031))).map Grid.toRows)
private def box27919_10_gram116_run0 : Option (Grid 12) := box27919_10_gram116_run0Rows.map Grid.ofRows
private theorem box27919_10_gram116_run0_eq : (box27919_10_gram114_right.bind (run row27919Orientation.signs 20 0x81626152813252716180213032106097978398738273617321739073807397538132703232717031)) = box27919_10_gram116_run0 := by decide +kernel

private theorem box27919_10_gram116_run : box27919_10_gram114_right.bind (run row27919Orientation.signs 20 0x81626152813252716180213032106097978398738273617321739073807397538132703232717031) = box27919_10_gram116_run0 :=
  box27919_10_gram116_run0_eq

def box27919_10_gram116 : Tree 12 := .close 20 0x81626152813252716180213032106097978398738273617321739073807397538132703232717031
private theorem box27919_10_gram116_checked : box27919_10_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram116_run (by decide +kernel)

def box27919_10_gram114 : Tree 12 := .split 18 0x967076216173632060529073507397539253403153216152764243715271427170314350 3 7 (87465267356617) box27919_10_gram115 box27919_10_gram116
private theorem box27919_10_gram114_checked : box27919_10_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram112_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram114_run box27919_10_gram114_left_eq box27919_10_gram114_right_eq box27919_10_gram115_checked box27919_10_gram116_checked

def box27919_10_gram112 : Tree 12 := .split 15 0x321070324251213032105471213032102130321097838273213032719870 1 7 (-101961684679403) box27919_10_gram113 box27919_10_gram114
private theorem box27919_10_gram112_checked : box27919_10_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram102_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram112_run box27919_10_gram112_left_eq box27919_10_gram112_right_eq box27919_10_gram113_checked box27919_10_gram114_checked

def box27919_10_gram102 : Tree 12 := .split 20 0x70323210978321303210852150219870213032109783827380739753213032102130827132717031 3 7 (81732581130038) box27919_10_gram103 box27919_10_gram112
theorem box27919_10_gram102_checked : box27919_10_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram102_run box27919_10_gram102_left_eq box27919_10_gram102_right_eq box27919_10_gram103_checked box27919_10_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
