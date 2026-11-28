module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram91_right.bind (run row5620Orientation.signs 8 0x2130321091848293932121303210213032102130321081629832213032968293))).map Grid.toRows)
private def box5620_10_gram137_run0 : Option (Grid 12) := box5620_10_gram137_run0Rows.map Grid.ofRows
private theorem box5620_10_gram137_run0_eq : (box5620_10_gram91_right.bind (run row5620Orientation.signs 8 0x2130321091848293932121303210213032102130321081629832213032968293)) = box5620_10_gram137_run0 := by decide +kernel

private def box5620_10_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram137_run0.bind (run row5620Orientation.signs 8 0x21303210918482939321213032102130))).map Grid.toRows)
private def box5620_10_gram137_run8 : Option (Grid 12) := box5620_10_gram137_run8Rows.map Grid.ofRows
private theorem box5620_10_gram137_run8_eq : (box5620_10_gram137_run0.bind (run row5620Orientation.signs 8 0x21303210918482939321213032102130)) = box5620_10_gram137_run8 := by decide +kernel

private theorem box5620_10_gram137_run : box5620_10_gram91_right.bind (run row5620Orientation.signs 16 0x2130321091848293932121303210213032102130321081629832213032968293) = box5620_10_gram137_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x2130321091848293932121303210213032102130321081629832213032968293 box5620_10_gram137_run0_eq (box5620_10_gram137_run8_eq)

private def box5620_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram137_run8 0 0 7 9 (-70267208676881) false).map Grid.toRows)
private def box5620_10_gram137_left : Option (Grid 12) := box5620_10_gram137_leftRows.map Grid.ofRows
private theorem box5620_10_gram137_left_eq : splitChild? row5620Orientation.signs box5620_10_gram137_run8 0 0 7 9 (-70267208676881) false = box5620_10_gram137_left := by decide +kernel

private def box5620_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram137_run8 0 0 7 9 (-70267208676881) true).map Grid.toRows)
private def box5620_10_gram137_right : Option (Grid 12) := box5620_10_gram137_rightRows.map Grid.ofRows
private theorem box5620_10_gram137_right_eq : splitChild? row5620Orientation.signs box5620_10_gram137_run8 0 0 7 9 (-70267208676881) true = box5620_10_gram137_right := by decide +kernel

private def box5620_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram137_left.bind (run row5620Orientation.signs 8 0x9184816281948293983293219184816298328293913293219184816298329132))).map Grid.toRows)
private def box5620_10_gram138_run0 : Option (Grid 12) := box5620_10_gram138_run0Rows.map Grid.ofRows
private theorem box5620_10_gram138_run0_eq : (box5620_10_gram137_left.bind (run row5620Orientation.signs 8 0x9184816281948293983293219184816298328293913293219184816298329132)) = box5620_10_gram138_run0 := by decide +kernel

private def box5620_10_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram138_run0.bind (run row5620Orientation.signs 8 0x91848162819482939832932191848162))).map Grid.toRows)
private def box5620_10_gram138_run8 : Option (Grid 12) := box5620_10_gram138_run8Rows.map Grid.ofRows
private theorem box5620_10_gram138_run8_eq : (box5620_10_gram138_run0.bind (run row5620Orientation.signs 8 0x91848162819482939832932191848162)) = box5620_10_gram138_run8 := by decide +kernel

private theorem box5620_10_gram138_run : box5620_10_gram137_left.bind (run row5620Orientation.signs 16 0x9184816281948293983293219184816298328293913293219184816298329132) = box5620_10_gram138_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x9184816281948293983293219184816298328293913293219184816298329132 box5620_10_gram138_run0_eq (box5620_10_gram138_run8_eq)

private def box5620_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram138_run8 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5620_10_gram138_left : Option (Grid 12) := box5620_10_gram138_leftRows.map Grid.ofRows
private theorem box5620_10_gram138_left_eq : splitChild? row5620Orientation.signs box5620_10_gram138_run8 0 0 7 9 (-93197953583197) false = box5620_10_gram138_left := by decide +kernel

private def box5620_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram138_run8 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5620_10_gram138_right : Option (Grid 12) := box5620_10_gram138_rightRows.map Grid.ofRows
private theorem box5620_10_gram138_right_eq : splitChild? row5620Orientation.signs box5620_10_gram138_run8 0 0 7 9 (-93197953583197) true = box5620_10_gram138_right := by decide +kernel

private theorem box5620_10_gram139_run : box5620_10_gram138_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram138_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram138_left

private def box5620_10_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram138_left 0 0 1 9 (55647236320351) false).map Grid.toRows)
private def box5620_10_gram139_left : Option (Grid 12) := box5620_10_gram139_leftRows.map Grid.ofRows
private theorem box5620_10_gram139_left_eq : splitChild? row5620Orientation.signs box5620_10_gram138_left 0 0 1 9 (55647236320351) false = box5620_10_gram139_left := by decide +kernel

private def box5620_10_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram138_left 0 0 1 9 (55647236320351) true).map Grid.toRows)
private def box5620_10_gram139_right : Option (Grid 12) := box5620_10_gram139_rightRows.map Grid.ofRows
private theorem box5620_10_gram139_right_eq : splitChild? row5620Orientation.signs box5620_10_gram138_left 0 0 1 9 (55647236320351) true = box5620_10_gram139_right := by decide +kernel

private def box5620_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram139_left.bind (run row5620Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5620_10_gram140_run0 : Option (Grid 12) := box5620_10_gram140_run0Rows.map Grid.ofRows
private theorem box5620_10_gram140_run0_eq : (box5620_10_gram139_left.bind (run row5620Orientation.signs 1 0x9231)) = box5620_10_gram140_run0 := by decide +kernel

private theorem box5620_10_gram140_run : box5620_10_gram139_left.bind (run row5620Orientation.signs 1 0x9231) = box5620_10_gram140_run0 :=
  box5620_10_gram140_run0_eq

def box5620_10_gram140 : Tree 12 := .close 1 0x9231
private theorem box5620_10_gram140_checked : box5620_10_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram139_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram140_run (by decide +kernel)

private def box5620_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram139_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321))).map Grid.toRows)
private def box5620_10_gram141_run0 : Option (Grid 12) := box5620_10_gram141_run0Rows.map Grid.ofRows
private theorem box5620_10_gram141_run0_eq : (box5620_10_gram139_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321)) = box5620_10_gram141_run0 := by decide +kernel

private theorem box5620_10_gram141_run : box5620_10_gram139_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321) = box5620_10_gram141_run0 :=
  box5620_10_gram141_run0_eq

def box5620_10_gram141 : Tree 12 := .close 6 0x819481629832829198419321
private theorem box5620_10_gram141_checked : box5620_10_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram139_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram141_run (by decide +kernel)

def box5620_10_gram139 : Tree 12 := .split 0 0x0 1 9 (55647236320351) box5620_10_gram140 box5620_10_gram141
private theorem box5620_10_gram139_checked : box5620_10_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram138_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram139_run box5620_10_gram139_left_eq box5620_10_gram139_right_eq box5620_10_gram140_checked box5620_10_gram141_checked

private def box5620_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram138_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983282919841819491737192))).map Grid.toRows)
private def box5620_10_gram142_run0 : Option (Grid 12) := box5620_10_gram142_run0Rows.map Grid.ofRows
private theorem box5620_10_gram142_run0_eq : (box5620_10_gram138_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983282919841819491737192)) = box5620_10_gram142_run0 := by decide +kernel

private def box5620_10_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram142_run0.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_10_gram142_run8 : Option (Grid 12) := box5620_10_gram142_run8Rows.map Grid.ofRows
private theorem box5620_10_gram142_run8_eq : (box5620_10_gram142_run0.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_10_gram142_run8 := by decide +kernel

private theorem box5620_10_gram142_run : box5620_10_gram138_right.bind (run row5620Orientation.signs 11 0x32103296928621868194983282919841819491737192) = box5620_10_gram142_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194983282919841819491737192 box5620_10_gram142_run0_eq (box5620_10_gram142_run8_eq)

def box5620_10_gram142 : Tree 12 := .close 11 0x32103296928621868194983282919841819491737192
private theorem box5620_10_gram142_checked : box5620_10_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram142_run (by decide +kernel)

def box5620_10_gram138 : Tree 12 := .split 16 0x9184816281948293983293219184816298328293913293219184816298329132 7 9 (-93197953583197) box5620_10_gram139 box5620_10_gram142
private theorem box5620_10_gram138_checked : box5620_10_gram138.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram137_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram138_run box5620_10_gram138_left_eq box5620_10_gram138_right_eq box5620_10_gram139_checked box5620_10_gram142_checked

private def box5620_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram137_right.bind (run row5620Orientation.signs 8 0x91848162829398329321719691847693829381629832913293219184829381629832932191848293816298329321))).map Grid.toRows)
private def box5620_10_gram143_run0 : Option (Grid 12) := box5620_10_gram143_run0Rows.map Grid.ofRows
private theorem box5620_10_gram143_run0_eq : (box5620_10_gram137_right.bind (run row5620Orientation.signs 8 0x91848162829398329321719691847693829381629832913293219184829381629832932191848293816298329321)) = box5620_10_gram143_run0 := by decide +kernel

private def box5620_10_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram143_run0.bind (run row5620Orientation.signs 8 0x918481628293983293217196918476938293816298329132932191848293))).map Grid.toRows)
private def box5620_10_gram143_run8 : Option (Grid 12) := box5620_10_gram143_run8Rows.map Grid.ofRows
private theorem box5620_10_gram143_run8_eq : (box5620_10_gram143_run0.bind (run row5620Orientation.signs 8 0x918481628293983293217196918476938293816298329132932191848293)) = box5620_10_gram143_run8 := by decide +kernel

private def box5620_10_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram143_run8.bind (run row5620Orientation.signs 7 0x9184816282939832932171969184))).map Grid.toRows)
private def box5620_10_gram143_run16 : Option (Grid 12) := box5620_10_gram143_run16Rows.map Grid.ofRows
private theorem box5620_10_gram143_run16_eq : (box5620_10_gram143_run8.bind (run row5620Orientation.signs 7 0x9184816282939832932171969184)) = box5620_10_gram143_run16 := by decide +kernel

private theorem box5620_10_gram143_run : box5620_10_gram137_right.bind (run row5620Orientation.signs 23 0x91848162829398329321719691847693829381629832913293219184829381629832932191848293816298329321) = box5620_10_gram143_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x91848162829398329321719691847693829381629832913293219184829381629832932191848293816298329321 box5620_10_gram143_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x918481628293983293217196918476938293816298329132932191848293 box5620_10_gram143_run8_eq (box5620_10_gram143_run16_eq))

private def box5620_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram143_run16 0 0 7 9 (-47336463770566) false).map Grid.toRows)
private def box5620_10_gram143_left : Option (Grid 12) := box5620_10_gram143_leftRows.map Grid.ofRows
private theorem box5620_10_gram143_left_eq : splitChild? row5620Orientation.signs box5620_10_gram143_run16 0 0 7 9 (-47336463770566) false = box5620_10_gram143_left := by decide +kernel

private def box5620_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram143_run16 0 0 7 9 (-47336463770566) true).map Grid.toRows)
private def box5620_10_gram143_right : Option (Grid 12) := box5620_10_gram143_rightRows.map Grid.ofRows
private theorem box5620_10_gram143_right_eq : splitChild? row5620Orientation.signs box5620_10_gram143_run16 0 0 7 9 (-47336463770566) true = box5620_10_gram143_right := by decide +kernel

private def box5620_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram143_left.bind (run row5620Orientation.signs 8 0x918491738162826198419821213032967196928681949184769391738162983282919841719681949173))).map Grid.toRows)
private def box5620_10_gram144_run0 : Option (Grid 12) := box5620_10_gram144_run0Rows.map Grid.ofRows
private theorem box5620_10_gram144_run0_eq : (box5620_10_gram143_left.bind (run row5620Orientation.signs 8 0x918491738162826198419821213032967196928681949184769391738162983282919841719681949173)) = box5620_10_gram144_run0 := by decide +kernel

private def box5620_10_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram144_run0.bind (run row5620Orientation.signs 8 0x9184917381628261984198212130329671969286819491847693))).map Grid.toRows)
private def box5620_10_gram144_run8 : Option (Grid 12) := box5620_10_gram144_run8Rows.map Grid.ofRows
private theorem box5620_10_gram144_run8_eq : (box5620_10_gram144_run0.bind (run row5620Orientation.signs 8 0x9184917381628261984198212130329671969286819491847693)) = box5620_10_gram144_run8 := by decide +kernel

private def box5620_10_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram144_run8.bind (run row5620Orientation.signs 5 0x91849173816282619841))).map Grid.toRows)
private def box5620_10_gram144_run16 : Option (Grid 12) := box5620_10_gram144_run16Rows.map Grid.ofRows
private theorem box5620_10_gram144_run16_eq : (box5620_10_gram144_run8.bind (run row5620Orientation.signs 5 0x91849173816282619841)) = box5620_10_gram144_run16 := by decide +kernel

private theorem box5620_10_gram144_run : box5620_10_gram143_left.bind (run row5620Orientation.signs 21 0x918491738162826198419821213032967196928681949184769391738162983282919841719681949173) = box5620_10_gram144_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x918491738162826198419821213032967196928681949184769391738162983282919841719681949173 box5620_10_gram144_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9184917381628261984198212130329671969286819491847693 box5620_10_gram144_run8_eq (box5620_10_gram144_run16_eq))

def box5620_10_gram144 : Tree 12 := .close 21 0x918491738162826198419821213032967196928681949184769391738162983282919841719681949173
private theorem box5620_10_gram144_checked : box5620_10_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram143_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram144_run (by decide +kernel)

private def box5620_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram143_right.bind (run row5620Orientation.signs 8 0x3281213083b7879632969286819491739832829198419321719691768194917371927691))).map Grid.toRows)
private def box5620_10_gram145_run0 : Option (Grid 12) := box5620_10_gram145_run0Rows.map Grid.ofRows
private theorem box5620_10_gram145_run0_eq : (box5620_10_gram143_right.bind (run row5620Orientation.signs 8 0x3281213083b7879632969286819491739832829198419321719691768194917371927691)) = box5620_10_gram145_run0 := by decide +kernel

private def box5620_10_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram145_run0.bind (run row5620Orientation.signs 8 0x3281213083b78796329692868194917398328291))).map Grid.toRows)
private def box5620_10_gram145_run8 : Option (Grid 12) := box5620_10_gram145_run8Rows.map Grid.ofRows
private theorem box5620_10_gram145_run8_eq : (box5620_10_gram145_run0.bind (run row5620Orientation.signs 8 0x3281213083b78796329692868194917398328291)) = box5620_10_gram145_run8 := by decide +kernel

private def box5620_10_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram145_run8.bind (run row5620Orientation.signs 2 0x32812130))).map Grid.toRows)
private def box5620_10_gram145_run16 : Option (Grid 12) := box5620_10_gram145_run16Rows.map Grid.ofRows
private theorem box5620_10_gram145_run16_eq : (box5620_10_gram145_run8.bind (run row5620Orientation.signs 2 0x32812130)) = box5620_10_gram145_run16 := by decide +kernel

private theorem box5620_10_gram145_run : box5620_10_gram143_right.bind (run row5620Orientation.signs 18 0x3281213083b7879632969286819491739832829198419321719691768194917371927691) = box5620_10_gram145_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x3281213083b7879632969286819491739832829198419321719691768194917371927691 box5620_10_gram145_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x3281213083b78796329692868194917398328291 box5620_10_gram145_run8_eq (box5620_10_gram145_run16_eq))

def box5620_10_gram145 : Tree 12 := .close 18 0x3281213083b7879632969286819491739832829198419321719691768194917371927691
private theorem box5620_10_gram145_checked : box5620_10_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram143_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram145_run (by decide +kernel)

def box5620_10_gram143 : Tree 12 := .split 23 0x91848162829398329321719691847693829381629832913293219184829381629832932191848293816298329321 7 9 (-47336463770566) box5620_10_gram144 box5620_10_gram145
private theorem box5620_10_gram143_checked : box5620_10_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram137_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram143_run box5620_10_gram143_left_eq box5620_10_gram143_right_eq box5620_10_gram144_checked box5620_10_gram145_checked

def box5620_10_gram137 : Tree 12 := .split 16 0x2130321091848293932121303210213032102130321081629832213032968293 7 9 (-70267208676881) box5620_10_gram138 box5620_10_gram143
theorem box5620_10_gram137_checked : box5620_10_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram137_run box5620_10_gram137_left_eq box5620_10_gram137_right_eq box5620_10_gram138_checked box5620_10_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
