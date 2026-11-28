module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram76_left.bind (run row27919Orientation.signs 8 0x32105021213032102130547182713271))).map Grid.toRows)
private def box27919_7_gram77_run0 : Option (Grid 12) := box27919_7_gram77_run0Rows.map Grid.ofRows
private theorem box27919_7_gram77_run0_eq : (box27919_7_gram76_left.bind (run row27919Orientation.signs 8 0x32105021213032102130547182713271)) = box27919_7_gram77_run0 := by decide +kernel

private theorem box27919_7_gram77_run : box27919_7_gram76_left.bind (run row27919Orientation.signs 8 0x32105021213032102130547182713271) = box27919_7_gram77_run0 :=
  box27919_7_gram77_run0_eq

private def box27919_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram77_run0 0 0 3 7 (90745389818228) false).map Grid.toRows)
private def box27919_7_gram77_left : Option (Grid 12) := box27919_7_gram77_leftRows.map Grid.ofRows
private theorem box27919_7_gram77_left_eq : splitChild? row27919Orientation.signs box27919_7_gram77_run0 0 0 3 7 (90745389818228) false = box27919_7_gram77_left := by decide +kernel

private def box27919_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram77_run0 0 0 3 7 (90745389818228) true).map Grid.toRows)
private def box27919_7_gram77_right : Option (Grid 12) := box27919_7_gram77_rightRows.map Grid.ofRows
private theorem box27919_7_gram77_right_eq : splitChild? row27919Orientation.signs box27919_7_gram77_run0 0 0 3 7 (90745389818228) true = box27919_7_gram77_right := by decide +kernel

private def box27919_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram77_left.bind (run row27919Orientation.signs 2 0x85214350))).map Grid.toRows)
private def box27919_7_gram78_run0 : Option (Grid 12) := box27919_7_gram78_run0Rows.map Grid.ofRows
private theorem box27919_7_gram78_run0_eq : (box27919_7_gram77_left.bind (run row27919Orientation.signs 2 0x85214350)) = box27919_7_gram78_run0 := by decide +kernel

private theorem box27919_7_gram78_run : box27919_7_gram77_left.bind (run row27919Orientation.signs 2 0x85214350) = box27919_7_gram78_run0 :=
  box27919_7_gram78_run0_eq

private def box27919_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram78_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27919_7_gram78_left : Option (Grid 12) := box27919_7_gram78_leftRows.map Grid.ofRows
private theorem box27919_7_gram78_left_eq : splitChild? row27919Orientation.signs box27919_7_gram78_run0 0 0 1 7 (-102345187875804) false = box27919_7_gram78_left := by decide +kernel

private def box27919_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram78_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27919_7_gram78_right : Option (Grid 12) := box27919_7_gram78_rightRows.map Grid.ofRows
private theorem box27919_7_gram78_right_eq : splitChild? row27919Orientation.signs box27919_7_gram78_run0 0 0 1 7 (-102345187875804) true = box27919_7_gram78_right := by decide +kernel

private def box27919_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram78_left.bind (run row27919Orientation.signs 18 0x52719870213032109783975370322130321098402130b1758073b7815471827132717031))).map Grid.toRows)
private def box27919_7_gram79_run0 : Option (Grid 12) := box27919_7_gram79_run0Rows.map Grid.ofRows
private theorem box27919_7_gram79_run0_eq : (box27919_7_gram78_left.bind (run row27919Orientation.signs 18 0x52719870213032109783975370322130321098402130b1758073b7815471827132717031)) = box27919_7_gram79_run0 := by decide +kernel

private theorem box27919_7_gram79_run : box27919_7_gram78_left.bind (run row27919Orientation.signs 18 0x52719870213032109783975370322130321098402130b1758073b7815471827132717031) = box27919_7_gram79_run0 :=
  box27919_7_gram79_run0_eq

private def box27919_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram79_run0 0 0 3 7 (79145591760653) false).map Grid.toRows)
private def box27919_7_gram79_left : Option (Grid 12) := box27919_7_gram79_leftRows.map Grid.ofRows
private theorem box27919_7_gram79_left_eq : splitChild? row27919Orientation.signs box27919_7_gram79_run0 0 0 3 7 (79145591760653) false = box27919_7_gram79_left := by decide +kernel

private def box27919_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram79_run0 0 0 3 7 (79145591760653) true).map Grid.toRows)
private def box27919_7_gram79_right : Option (Grid 12) := box27919_7_gram79_rightRows.map Grid.ofRows
private theorem box27919_7_gram79_right_eq : splitChild? row27919Orientation.signs box27919_7_gram79_run0 0 0 3 7 (79145591760653) true = box27919_7_gram79_right := by decide +kernel

private def box27919_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram79_left.bind (run row27919Orientation.signs 28 0x9683987363b9b387b785b17585739253b7818541b32153216320528760848573b152b2818471854140315321978382738173807343717031))).map Grid.toRows)
private def box27919_7_gram80_run0 : Option (Grid 12) := box27919_7_gram80_run0Rows.map Grid.ofRows
private theorem box27919_7_gram80_run0_eq : (box27919_7_gram79_left.bind (run row27919Orientation.signs 28 0x9683987363b9b387b785b17585739253b7818541b32153216320528760848573b152b2818471854140315321978382738173807343717031)) = box27919_7_gram80_run0 := by decide +kernel

private theorem box27919_7_gram80_run : box27919_7_gram79_left.bind (run row27919Orientation.signs 28 0x9683987363b9b387b785b17585739253b7818541b32153216320528760848573b152b2818471854140315321978382738173807343717031) = box27919_7_gram80_run0 :=
  box27919_7_gram80_run0_eq

private def box27919_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram80_run0 0 0 1 7 (-108145086904591) false).map Grid.toRows)
private def box27919_7_gram80_left : Option (Grid 12) := box27919_7_gram80_leftRows.map Grid.ofRows
private theorem box27919_7_gram80_left_eq : splitChild? row27919Orientation.signs box27919_7_gram80_run0 0 0 1 7 (-108145086904591) false = box27919_7_gram80_left := by decide +kernel

private def box27919_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram80_run0 0 0 1 7 (-108145086904591) true).map Grid.toRows)
private def box27919_7_gram80_right : Option (Grid 12) := box27919_7_gram80_rightRows.map Grid.ofRows
private theorem box27919_7_gram80_right_eq : splitChild? row27919Orientation.signs box27919_7_gram80_run0 0 0 1 7 (-108145086904591) true = box27919_7_gram80_right := by decide +kernel

private def box27919_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram80_left.bind (run row27919Orientation.signs 32 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291b28152714251a54153212130632063b9b387528792b6b475b175a394a1946084928382739173817380739453b15291527032b781b28184715471437182713271))).map Grid.toRows)
private def box27919_7_gram81_run0 : Option (Grid 12) := box27919_7_gram81_run0Rows.map Grid.ofRows
private theorem box27919_7_gram81_run0_eq : (box27919_7_gram80_left.bind (run row27919Orientation.signs 32 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291b28152714251a54153212130632063b9b387528792b6b475b175a394a1946084928382739173817380739453b15291527032b781b28184715471437182713271)) = box27919_7_gram81_run0 := by decide +kernel

private def box27919_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram81_run0.bind (run row27919Orientation.signs 12 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291))).map Grid.toRows)
private def box27919_7_gram81_run32 : Option (Grid 12) := box27919_7_gram81_run32Rows.map Grid.ofRows
private theorem box27919_7_gram81_run32_eq : (box27919_7_gram81_run0.bind (run row27919Orientation.signs 12 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291)) = box27919_7_gram81_run32 := by decide +kernel

private theorem box27919_7_gram81_run : box27919_7_gram80_left.bind (run row27919Orientation.signs 44 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291b28152714251a54153212130632063b9b387528792b6b475b175a394a1946084928382739173817380739453b15291527032b781b28184715471437182713271) = box27919_7_gram81_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291b28152714251a54153212130632063b9b387528792b6b475b175a394a1946084928382739173817380739453b15291527032b781b28184715471437182713271 box27919_7_gram81_run0_eq (box27919_7_gram81_run32_eq)

def box27919_7_gram81 : Tree 12 := .close 44 0x42a9a2b692b6b2a6a295965394539253a54365b2ba42a291b28152714251a54153212130632063b9b387528792b6b475b175a394a1946084928382739173817380739453b15291527032b781b28184715471437182713271
private theorem box27919_7_gram81_checked : box27919_7_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram81_run (by decide +kernel)

private def box27919_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram80_right.bind (run row27919Orientation.signs 32 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175b3846084857396539253a54365b2b152b781b2818471854153414031632063b9b387b475a3946084a57481739453b152b781b28184715471537143715271b321))).map Grid.toRows)
private def box27919_7_gram82_run0 : Option (Grid 12) := box27919_7_gram82_run0Rows.map Grid.ofRows
private theorem box27919_7_gram82_run0_eq : (box27919_7_gram80_right.bind (run row27919Orientation.signs 32 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175b3846084857396539253a54365b2b152b781b2818471854153414031632063b9b387b475a3946084a57481739453b152b781b28184715471537143715271b321)) = box27919_7_gram82_run0 := by decide +kernel

private def box27919_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram82_run0.bind (run row27919Orientation.signs 14 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175))).map Grid.toRows)
private def box27919_7_gram82_run32 : Option (Grid 12) := box27919_7_gram82_run32Rows.map Grid.ofRows
private theorem box27919_7_gram82_run32_eq : (box27919_7_gram82_run0.bind (run row27919Orientation.signs 14 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175)) = box27919_7_gram82_run32 := by decide +kernel

private theorem box27919_7_gram82_run : box27919_7_gram80_right.bind (run row27919Orientation.signs 46 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175b3846084857396539253a54365b2b152b781b2818471854153414031632063b9b387b475a3946084a57481739453b152b781b28184715471537143715271b321) = box27919_7_gram82_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175b3846084857396539253a54365b2b152b781b2818471854153414031632063b9b387b475a3946084a57481739453b152b781b28184715471537143715271b321 box27919_7_gram82_run0_eq (box27919_7_gram82_run32_eq)

def box27919_7_gram82 : Tree 12 := .close 46 0xa563a54365b2a592a352a532b281632063b9b387528792b6a395b175b3846084857396539253a54365b2b152b781b2818471854153414031632063b9b387b475a3946084a57481739453b152b781b28184715471537143715271b321
private theorem box27919_7_gram82_checked : box27919_7_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram82_run (by decide +kernel)

def box27919_7_gram80 : Tree 12 := .split 28 0x9683987363b9b387b785b17585739253b7818541b32153216320528760848573b152b2818471854140315321978382738173807343717031 1 7 (-108145086904591) box27919_7_gram81 box27919_7_gram82
private theorem box27919_7_gram80_checked : box27919_7_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram80_run box27919_7_gram80_left_eq box27919_7_gram80_right_eq box27919_7_gram81_checked box27919_7_gram82_checked

private def box27919_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram79_right.bind (run row27919Orientation.signs 25 0x97327321321092b6978392839873965365b26352b28152717321532121306320812032108273217380736052503232717031))).map Grid.toRows)
private def box27919_7_gram83_run0 : Option (Grid 12) := box27919_7_gram83_run0Rows.map Grid.ofRows
private theorem box27919_7_gram83_run0_eq : (box27919_7_gram79_right.bind (run row27919Orientation.signs 25 0x97327321321092b6978392839873965365b26352b28152717321532121306320812032108273217380736052503232717031)) = box27919_7_gram83_run0 := by decide +kernel

private theorem box27919_7_gram83_run : box27919_7_gram79_right.bind (run row27919Orientation.signs 25 0x97327321321092b6978392839873965365b26352b28152717321532121306320812032108273217380736052503232717031) = box27919_7_gram83_run0 :=
  box27919_7_gram83_run0_eq

def box27919_7_gram83 : Tree 12 := .close 25 0x97327321321092b6978392839873965365b26352b28152717321532121306320812032108273217380736052503232717031
private theorem box27919_7_gram83_checked : box27919_7_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram83_run (by decide +kernel)

def box27919_7_gram79 : Tree 12 := .split 18 0x52719870213032109783975370322130321098402130b1758073b7815471827132717031 3 7 (79145591760653) box27919_7_gram80 box27919_7_gram83
private theorem box27919_7_gram79_checked : box27919_7_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram79_run box27919_7_gram79_left_eq box27919_7_gram79_right_eq box27919_7_gram80_checked box27919_7_gram83_checked

private def box27919_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram78_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031))).map Grid.toRows)
private def box27919_7_gram84_run0 : Option (Grid 12) := box27919_7_gram84_run0Rows.map Grid.ofRows
private theorem box27919_7_gram84_run0_eq : (box27919_7_gram78_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031)) = box27919_7_gram84_run0 := by decide +kernel

private theorem box27919_7_gram84_run : box27919_7_gram78_right.bind (run row27919Orientation.signs 8 0x98408471403181738073547143717031) = box27919_7_gram84_run0 :=
  box27919_7_gram84_run0_eq

private def box27919_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram84_run0 0 0 3 7 (79145591760653) false).map Grid.toRows)
private def box27919_7_gram84_left : Option (Grid 12) := box27919_7_gram84_leftRows.map Grid.ofRows
private theorem box27919_7_gram84_left_eq : splitChild? row27919Orientation.signs box27919_7_gram84_run0 0 0 3 7 (79145591760653) false = box27919_7_gram84_left := by decide +kernel

private def box27919_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram84_run0 0 0 3 7 (79145591760653) true).map Grid.toRows)
private def box27919_7_gram84_right : Option (Grid 12) := box27919_7_gram84_rightRows.map Grid.ofRows
private theorem box27919_7_gram84_right_eq : splitChild? row27919Orientation.signs box27919_7_gram84_run0 0 0 3 7 (79145591760653) true = box27919_7_gram84_right := by decide +kernel

private def box27919_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram84_left.bind (run row27919Orientation.signs 4 0x9783534181734371))).map Grid.toRows)
private def box27919_7_gram85_run0 : Option (Grid 12) := box27919_7_gram85_run0Rows.map Grid.ofRows
private theorem box27919_7_gram85_run0_eq : (box27919_7_gram84_left.bind (run row27919Orientation.signs 4 0x9783534181734371)) = box27919_7_gram85_run0 := by decide +kernel

private theorem box27919_7_gram85_run : box27919_7_gram84_left.bind (run row27919Orientation.signs 4 0x9783534181734371) = box27919_7_gram85_run0 :=
  box27919_7_gram85_run0_eq

private def box27919_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram85_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27919_7_gram85_left : Option (Grid 12) := box27919_7_gram85_leftRows.map Grid.ofRows
private theorem box27919_7_gram85_left_eq : splitChild? row27919Orientation.signs box27919_7_gram85_run0 0 0 1 7 (-96545288847017) false = box27919_7_gram85_left := by decide +kernel

private def box27919_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram85_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27919_7_gram85_right : Option (Grid 12) := box27919_7_gram85_rightRows.map Grid.ofRows
private theorem box27919_7_gram85_right_eq : splitChild? row27919Orientation.signs box27919_7_gram85_run0 0 0 1 7 (-96545288847017) true = box27919_7_gram85_right := by decide +kernel

private def box27919_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram85_left.bind (run row27919Orientation.signs 32 0xa5325271a5902130321032a5a395a543a062a3525021213032105287a395a29560848573907397539253a5435341403121305287a394a5748273807394538571847154714371827132717031))).map Grid.toRows)
private def box27919_7_gram86_run0 : Option (Grid 12) := box27919_7_gram86_run0Rows.map Grid.ofRows
private theorem box27919_7_gram86_run0_eq : (box27919_7_gram85_left.bind (run row27919Orientation.signs 32 0xa5325271a5902130321032a5a395a543a062a3525021213032105287a395a29560848573907397539253a5435341403121305287a394a5748273807394538571847154714371827132717031)) = box27919_7_gram86_run0 := by decide +kernel

private def box27919_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram86_run0.bind (run row27919Orientation.signs 6 0xa5325271a5902130321032a5))).map Grid.toRows)
private def box27919_7_gram86_run32 : Option (Grid 12) := box27919_7_gram86_run32Rows.map Grid.ofRows
private theorem box27919_7_gram86_run32_eq : (box27919_7_gram86_run0.bind (run row27919Orientation.signs 6 0xa5325271a5902130321032a5)) = box27919_7_gram86_run32 := by decide +kernel

private theorem box27919_7_gram86_run : box27919_7_gram85_left.bind (run row27919Orientation.signs 38 0xa5325271a5902130321032a5a395a543a062a3525021213032105287a395a29560848573907397539253a5435341403121305287a394a5748273807394538571847154714371827132717031) = box27919_7_gram86_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa5325271a5902130321032a5a395a543a062a3525021213032105287a395a29560848573907397539253a5435341403121305287a394a5748273807394538571847154714371827132717031 box27919_7_gram86_run0_eq (box27919_7_gram86_run32_eq)

def box27919_7_gram86 : Tree 12 := .close 38 0xa5325271a5902130321032a5a395a543a062a3525021213032105287a395a29560848573907397539253a5435341403121305287a394a5748273807394538571847154714371827132717031
private theorem box27919_7_gram86_checked : box27919_7_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram86_run (by decide +kernel)

private def box27919_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram85_right.bind (run row27919Orientation.signs 32 0xa592a532953252713271a590213092a532a5a3959253a543a062a352a0315287a395a295a194608485738273917390739753a2539253a54385718471534140313270a394a57481739453547143717031))).map Grid.toRows)
private def box27919_7_gram87_run0 : Option (Grid 12) := box27919_7_gram87_run0Rows.map Grid.ofRows
private theorem box27919_7_gram87_run0_eq : (box27919_7_gram85_right.bind (run row27919Orientation.signs 32 0xa592a532953252713271a590213092a532a5a3959253a543a062a352a0315287a395a295a194608485738273917390739753a2539253a54385718471534140313270a394a57481739453547143717031)) = box27919_7_gram87_run0 := by decide +kernel

private def box27919_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram87_run0.bind (run row27919Orientation.signs 8 0xa592a532953252713271a590213092a5))).map Grid.toRows)
private def box27919_7_gram87_run32 : Option (Grid 12) := box27919_7_gram87_run32Rows.map Grid.ofRows
private theorem box27919_7_gram87_run32_eq : (box27919_7_gram87_run0.bind (run row27919Orientation.signs 8 0xa592a532953252713271a590213092a5)) = box27919_7_gram87_run32 := by decide +kernel

private theorem box27919_7_gram87_run : box27919_7_gram85_right.bind (run row27919Orientation.signs 40 0xa592a532953252713271a590213092a532a5a3959253a543a062a352a0315287a395a295a194608485738273917390739753a2539253a54385718471534140313270a394a57481739453547143717031) = box27919_7_gram87_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0xa592a532953252713271a590213092a532a5a3959253a543a062a352a0315287a395a295a194608485738273917390739753a2539253a54385718471534140313270a394a57481739453547143717031 box27919_7_gram87_run0_eq (box27919_7_gram87_run32_eq)

def box27919_7_gram87 : Tree 12 := .close 40 0xa592a532953252713271a590213092a532a5a3959253a543a062a352a0315287a395a295a194608485738273917390739753a2539253a54385718471534140313270a394a57481739453547143717031
private theorem box27919_7_gram87_checked : box27919_7_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram87_run (by decide +kernel)

def box27919_7_gram85 : Tree 12 := .split 4 0x9783534181734371 1 7 (-96545288847017) box27919_7_gram86 box27919_7_gram87
private theorem box27919_7_gram85_checked : box27919_7_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram85_run box27919_7_gram85_left_eq box27919_7_gram85_right_eq box27919_7_gram86_checked box27919_7_gram87_checked

private def box27919_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram84_right.bind (run row27919Orientation.signs 15 0x827332104251213032102130321021303210403121309783817343713271))).map Grid.toRows)
private def box27919_7_gram88_run0 : Option (Grid 12) := box27919_7_gram88_run0Rows.map Grid.ofRows
private theorem box27919_7_gram88_run0_eq : (box27919_7_gram84_right.bind (run row27919Orientation.signs 15 0x827332104251213032102130321021303210403121309783817343713271)) = box27919_7_gram88_run0 := by decide +kernel

private theorem box27919_7_gram88_run : box27919_7_gram84_right.bind (run row27919Orientation.signs 15 0x827332104251213032102130321021303210403121309783817343713271) = box27919_7_gram88_run0 :=
  box27919_7_gram88_run0_eq

private def box27919_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram88_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27919_7_gram88_left : Option (Grid 12) := box27919_7_gram88_leftRows.map Grid.ofRows
private theorem box27919_7_gram88_left_eq : splitChild? row27919Orientation.signs box27919_7_gram88_run0 0 0 1 7 (-96545288847017) false = box27919_7_gram88_left := by decide +kernel

private def box27919_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram88_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27919_7_gram88_right : Option (Grid 12) := box27919_7_gram88_rightRows.map Grid.ofRows
private theorem box27919_7_gram88_right_eq : splitChild? row27919Orientation.signs box27919_7_gram88_run0 0 0 1 7 (-96545288847017) true = box27919_7_gram88_right := by decide +kernel

private def box27919_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram88_left.bind (run row27919Orientation.signs 29 0x21b66182618482732130321064a99683987397539453b2818471532121306320b1756084817380736352b7818471547143718271527132717031))).map Grid.toRows)
private def box27919_7_gram89_run0 : Option (Grid 12) := box27919_7_gram89_run0Rows.map Grid.ofRows
private theorem box27919_7_gram89_run0_eq : (box27919_7_gram88_left.bind (run row27919Orientation.signs 29 0x21b66182618482732130321064a99683987397539453b2818471532121306320b1756084817380736352b7818471547143718271527132717031)) = box27919_7_gram89_run0 := by decide +kernel

private theorem box27919_7_gram89_run : box27919_7_gram88_left.bind (run row27919Orientation.signs 29 0x21b66182618482732130321064a99683987397539453b2818471532121306320b1756084817380736352b7818471547143718271527132717031) = box27919_7_gram89_run0 :=
  box27919_7_gram89_run0_eq

def box27919_7_gram89 : Tree 12 := .close 29 0x21b66182618482732130321064a99683987397539453b2818471532121306320b1756084817380736352b7818471547143718271527132717031
private theorem box27919_7_gram89_checked : box27919_7_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram89_run (by decide +kernel)

private def box27919_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram88_right.bind (run row27919Orientation.signs 32 0x21b66182618464a9962092b66084968363b964a9b384b2819670b475b175b7817621b375b1756173764264806320b7856084987385739073975394539253857184715341403181738073615254714371527142717031))).map Grid.toRows)
private def box27919_7_gram90_run0 : Option (Grid 12) := box27919_7_gram90_run0Rows.map Grid.ofRows
private theorem box27919_7_gram90_run0_eq : (box27919_7_gram88_right.bind (run row27919Orientation.signs 32 0x21b66182618464a9962092b66084968363b964a9b384b2819670b475b175b7817621b375b1756173764264806320b7856084987385739073975394539253857184715341403181738073615254714371527142717031)) = box27919_7_gram90_run0 := by decide +kernel

private def box27919_7_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram90_run0.bind (run row27919Orientation.signs 11 0x21b66182618464a9962092b66084968363b964a9b384))).map Grid.toRows)
private def box27919_7_gram90_run32 : Option (Grid 12) := box27919_7_gram90_run32Rows.map Grid.ofRows
private theorem box27919_7_gram90_run32_eq : (box27919_7_gram90_run0.bind (run row27919Orientation.signs 11 0x21b66182618464a9962092b66084968363b964a9b384)) = box27919_7_gram90_run32 := by decide +kernel

private theorem box27919_7_gram90_run : box27919_7_gram88_right.bind (run row27919Orientation.signs 43 0x21b66182618464a9962092b66084968363b964a9b384b2819670b475b175b7817621b375b1756173764264806320b7856084987385739073975394539253857184715341403181738073615254714371527142717031) = box27919_7_gram90_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x21b66182618464a9962092b66084968363b964a9b384b2819670b475b175b7817621b375b1756173764264806320b7856084987385739073975394539253857184715341403181738073615254714371527142717031 box27919_7_gram90_run0_eq (box27919_7_gram90_run32_eq)

def box27919_7_gram90 : Tree 12 := .close 43 0x21b66182618464a9962092b66084968363b964a9b384b2819670b475b175b7817621b375b1756173764264806320b7856084987385739073975394539253857184715341403181738073615254714371527142717031
private theorem box27919_7_gram90_checked : box27919_7_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram90_run (by decide +kernel)

def box27919_7_gram88 : Tree 12 := .split 15 0x827332104251213032102130321021303210403121309783817343713271 1 7 (-96545288847017) box27919_7_gram89 box27919_7_gram90
private theorem box27919_7_gram88_checked : box27919_7_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram88_run box27919_7_gram88_left_eq box27919_7_gram88_right_eq box27919_7_gram89_checked box27919_7_gram90_checked

def box27919_7_gram84 : Tree 12 := .split 8 0x98408471403181738073547143717031 3 7 (79145591760653) box27919_7_gram85 box27919_7_gram88
private theorem box27919_7_gram84_checked : box27919_7_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram84_run box27919_7_gram84_left_eq box27919_7_gram84_right_eq box27919_7_gram85_checked box27919_7_gram88_checked

def box27919_7_gram78 : Tree 12 := .split 2 0x85214350 1 7 (-102345187875804) box27919_7_gram79 box27919_7_gram84
private theorem box27919_7_gram78_checked : box27919_7_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram78_run box27919_7_gram78_left_eq box27919_7_gram78_right_eq box27919_7_gram79_checked box27919_7_gram84_checked

private def box27919_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram77_right.bind (run row27919Orientation.signs 32 0x608480736453658260824372853280324081847154714371527142714251703186217321532121306320612032108273807363526152605281327132703250325271732153212130321082732130321021733271))).map Grid.toRows)
private def box27919_7_gram91_run0 : Option (Grid 12) := box27919_7_gram91_run0Rows.map Grid.ofRows
private theorem box27919_7_gram91_run0_eq : (box27919_7_gram77_right.bind (run row27919Orientation.signs 32 0x608480736453658260824372853280324081847154714371527142714251703186217321532121306320612032108273807363526152605281327132703250325271732153212130321082732130321021733271)) = box27919_7_gram91_run0 := by decide +kernel

private def box27919_7_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram91_run0.bind (run row27919Orientation.signs 10 0x6084807364536582608243728532803240818471))).map Grid.toRows)
private def box27919_7_gram91_run32 : Option (Grid 12) := box27919_7_gram91_run32Rows.map Grid.ofRows
private theorem box27919_7_gram91_run32_eq : (box27919_7_gram91_run0.bind (run row27919Orientation.signs 10 0x6084807364536582608243728532803240818471)) = box27919_7_gram91_run32 := by decide +kernel

private theorem box27919_7_gram91_run : box27919_7_gram77_right.bind (run row27919Orientation.signs 42 0x608480736453658260824372853280324081847154714371527142714251703186217321532121306320612032108273807363526152605281327132703250325271732153212130321082732130321021733271) = box27919_7_gram91_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x608480736453658260824372853280324081847154714371527142714251703186217321532121306320612032108273807363526152605281327132703250325271732153212130321082732130321021733271 box27919_7_gram91_run0_eq (box27919_7_gram91_run32_eq)

def box27919_7_gram91 : Tree 12 := .close 42 0x608480736453658260824372853280324081847154714371527142714251703186217321532121306320612032108273807363526152605281327132703250325271732153212130321082732130321021733271
private theorem box27919_7_gram91_checked : box27919_7_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram91_run (by decide +kernel)

def box27919_7_gram77 : Tree 12 := .split 8 0x32105021213032102130547182713271 3 7 (90745389818228) box27919_7_gram78 box27919_7_gram91
theorem box27919_7_gram77_checked : box27919_7_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram77_run box27919_7_gram77_left_eq box27919_7_gram77_right_eq box27919_7_gram78_checked box27919_7_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
