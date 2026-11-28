module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram150_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram168_run0 : Option (Grid 12) := box30328_17_gram168_run0Rows.map Grid.ofRows
private theorem box30328_17_gram168_run0_eq : (box30328_17_gram150_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram168_run0 := by decide +kernel

private theorem box30328_17_gram168_run : box30328_17_gram150_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram168_run0 :=
  box30328_17_gram168_run0_eq

private def box30328_17_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram168_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram168_left : Option (Grid 12) := box30328_17_gram168_leftRows.map Grid.ofRows
private theorem box30328_17_gram168_left_eq : splitChild? row30328Orientation.signs box30328_17_gram168_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram168_left := by decide +kernel

private def box30328_17_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram168_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram168_right : Option (Grid 12) := box30328_17_gram168_rightRows.map Grid.ofRows
private theorem box30328_17_gram168_right_eq : splitChild? row30328Orientation.signs box30328_17_gram168_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram168_right := by decide +kernel

private def box30328_17_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram168_left.bind (run row30328Orientation.signs 30 0xb3a0a37232a0a37232a0a37232a0a37232a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052b271a051a8b571a5ba75a372a172327072507150))).map Grid.toRows)
private def box30328_17_gram169_run0 : Option (Grid 12) := box30328_17_gram169_run0Rows.map Grid.ofRows
private theorem box30328_17_gram169_run0_eq : (box30328_17_gram168_left.bind (run row30328Orientation.signs 30 0xb3a0a37232a0a37232a0a37232a0a37232a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052b271a051a8b571a5ba75a372a172327072507150)) = box30328_17_gram169_run0 := by decide +kernel

private theorem box30328_17_gram169_run : box30328_17_gram168_left.bind (run row30328Orientation.signs 30 0xb3a0a37232a0a37232a0a37232a0a37232a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052b271a051a8b571a5ba75a372a172327072507150) = box30328_17_gram169_run0 :=
  box30328_17_gram169_run0_eq

private def box30328_17_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram169_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram169_left : Option (Grid 12) := box30328_17_gram169_leftRows.map Grid.ofRows
private theorem box30328_17_gram169_left_eq : splitChild? row30328Orientation.signs box30328_17_gram169_run0 0 0 0 7 (103422215487222) false = box30328_17_gram169_left := by decide +kernel

private def box30328_17_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram169_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram169_right : Option (Grid 12) := box30328_17_gram169_rightRows.map Grid.ofRows
private theorem box30328_17_gram169_right_eq : splitChild? row30328Orientation.signs box30328_17_gram169_run0 0 0 0 7 (103422215487222) true = box30328_17_gram169_right := by decide +kernel

private def box30328_17_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram169_left.bind (run row30328Orientation.signs 6 0x31b780738753b37053707150))).map Grid.toRows)
private def box30328_17_gram170_run0 : Option (Grid 12) := box30328_17_gram170_run0Rows.map Grid.ofRows
private theorem box30328_17_gram170_run0_eq : (box30328_17_gram169_left.bind (run row30328Orientation.signs 6 0x31b780738753b37053707150)) = box30328_17_gram170_run0 := by decide +kernel

private theorem box30328_17_gram170_run : box30328_17_gram169_left.bind (run row30328Orientation.signs 6 0x31b780738753b37053707150) = box30328_17_gram170_run0 :=
  box30328_17_gram170_run0_eq

private def box30328_17_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram170_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram170_left : Option (Grid 12) := box30328_17_gram170_leftRows.map Grid.ofRows
private theorem box30328_17_gram170_left_eq : splitChild? row30328Orientation.signs box30328_17_gram170_run0 0 0 0 5 (149506922515527) false = box30328_17_gram170_left := by decide +kernel

private def box30328_17_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram170_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram170_right : Option (Grid 12) := box30328_17_gram170_rightRows.map Grid.ofRows
private theorem box30328_17_gram170_right_eq : splitChild? row30328Orientation.signs box30328_17_gram170_run0 0 0 0 5 (149506922515527) true = box30328_17_gram170_right := by decide +kernel

private def box30328_17_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram170_left.bind (run row30328Orientation.signs 31 0x85208276807387508730805282b6867282b687b3825386a0b3703210a0b5b0a58073a8538753a672a3726072b052a0515370327031707250715021508230))).map Grid.toRows)
private def box30328_17_gram171_run0 : Option (Grid 12) := box30328_17_gram171_run0Rows.map Grid.ofRows
private theorem box30328_17_gram171_run0_eq : (box30328_17_gram170_left.bind (run row30328Orientation.signs 31 0x85208276807387508730805282b6867282b687b3825386a0b3703210a0b5b0a58073a8538753a672a3726072b052a0515370327031707250715021508230)) = box30328_17_gram171_run0 := by decide +kernel

private theorem box30328_17_gram171_run : box30328_17_gram170_left.bind (run row30328Orientation.signs 31 0x85208276807387508730805282b6867282b687b3825386a0b3703210a0b5b0a58073a8538753a672a3726072b052a0515370327031707250715021508230) = box30328_17_gram171_run0 :=
  box30328_17_gram171_run0_eq

def box30328_17_gram171 : Tree 12 := .close 31 0x85208276807387508730805282b6867282b687b3825386a0b3703210a0b5b0a58073a8538753a672a3726072b052a0515370327031707250715021508230
private theorem box30328_17_gram171_checked : box30328_17_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram171_run (by decide +kernel)

private def box30328_17_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram170_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram172_run0 : Option (Grid 12) := box30328_17_gram172_run0Rows.map Grid.ofRows
private theorem box30328_17_gram172_run0_eq : (box30328_17_gram170_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram172_run0 := by decide +kernel

private theorem box30328_17_gram172_run : box30328_17_gram170_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram172_run0 :=
  box30328_17_gram172_run0_eq

def box30328_17_gram172 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram172_checked : box30328_17_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram172_run (by decide +kernel)

def box30328_17_gram170 : Tree 12 := .split 6 0x31b780738753b37053707150 0 5 (149506922515527) box30328_17_gram171 box30328_17_gram172
private theorem box30328_17_gram170_checked : box30328_17_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram169_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram170_run box30328_17_gram170_left_eq box30328_17_gram170_right_eq box30328_17_gram171_checked box30328_17_gram172_checked

private def box30328_17_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram169_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram173_run0 : Option (Grid 12) := box30328_17_gram173_run0Rows.map Grid.ofRows
private theorem box30328_17_gram173_run0_eq : (box30328_17_gram169_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram173_run0 := by decide +kernel

private theorem box30328_17_gram173_run : box30328_17_gram169_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram173_run0 :=
  box30328_17_gram173_run0_eq

def box30328_17_gram173 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram173_checked : box30328_17_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram173_run (by decide +kernel)

def box30328_17_gram169 : Tree 12 := .split 30 0xb3a0a37232a0a37232a0a37232a0a37232a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052b271a051a8b571a5ba75a372a172327072507150 0 7 (103422215487222) box30328_17_gram170 box30328_17_gram173
private theorem box30328_17_gram169_checked : box30328_17_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram169_run box30328_17_gram169_left_eq box30328_17_gram169_right_eq box30328_17_gram170_checked box30328_17_gram173_checked

private def box30328_17_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram168_right.bind (run row30328Orientation.signs 32 0xa37232a072b5a0b571a5a3726372b052a051a1b0b2a072a032a0a37072b5a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram174_run0 : Option (Grid 12) := box30328_17_gram174_run0Rows.map Grid.ofRows
private theorem box30328_17_gram174_run0_eq : (box30328_17_gram168_right.bind (run row30328Orientation.signs 32 0xa37232a072b5a0b571a5a3726372b052a051a1b0b2a072a032a0a37072b5a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_17_gram174_run0 := by decide +kernel

private def box30328_17_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram174_run0.bind (run row30328Orientation.signs 1 0xa372))).map Grid.toRows)
private def box30328_17_gram174_run32 : Option (Grid 12) := box30328_17_gram174_run32Rows.map Grid.ofRows
private theorem box30328_17_gram174_run32_eq : (box30328_17_gram174_run0.bind (run row30328Orientation.signs 1 0xa372)) = box30328_17_gram174_run32 := by decide +kernel

private theorem box30328_17_gram174_run : box30328_17_gram168_right.bind (run row30328Orientation.signs 33 0xa37232a072b5a0b571a5a3726372b052a051a1b0b2a072a032a0a37072b5a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_17_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa37232a072b5a0b571a5a3726372b052a051a1b0b2a072a032a0a37072b5a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_17_gram174_run0_eq (box30328_17_gram174_run32_eq)

private def box30328_17_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram174_run32 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram174_left : Option (Grid 12) := box30328_17_gram174_leftRows.map Grid.ofRows
private theorem box30328_17_gram174_left_eq : splitChild? row30328Orientation.signs box30328_17_gram174_run32 0 0 0 7 (103422215487222) false = box30328_17_gram174_left := by decide +kernel

private def box30328_17_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram174_run32 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram174_right : Option (Grid 12) := box30328_17_gram174_rightRows.map Grid.ofRows
private theorem box30328_17_gram174_right_eq : splitChild? row30328Orientation.signs box30328_17_gram174_run32 0 0 0 7 (103422215487222) true = box30328_17_gram174_right := by decide +kernel

private def box30328_17_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram174_left.bind (run row30328Orientation.signs 32 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b05286a0b2a072a08073a853a672a8b78753a3725310321053b7b370317031b76072b052b071a051a1b071b0b3a0b2a072a0a372a072b052b271b07171b072a032a0))).map Grid.toRows)
private def box30328_17_gram175_run0 : Option (Grid 12) := box30328_17_gram175_run0Rows.map Grid.ofRows
private theorem box30328_17_gram175_run0_eq : (box30328_17_gram174_left.bind (run row30328Orientation.signs 32 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b05286a0b2a072a08073a853a672a8b78753a3725310321053b7b370317031b76072b052b071a051a1b071b0b3a0b2a072a0a372a072b052b271b07171b072a032a0)) = box30328_17_gram175_run0 := by decide +kernel

private def box30328_17_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram175_run0.bind (run row30328Orientation.signs 32 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b052))).map Grid.toRows)
private def box30328_17_gram175_run32 : Option (Grid 12) := box30328_17_gram175_run32Rows.map Grid.ofRows
private theorem box30328_17_gram175_run32_eq : (box30328_17_gram175_run0.bind (run row30328Orientation.signs 32 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b052)) = box30328_17_gram175_run32 := by decide +kernel

private def box30328_17_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram175_run32.bind (run row30328Orientation.signs 8 0x63b86587876560738653637087306520))).map Grid.toRows)
private def box30328_17_gram175_run64 : Option (Grid 12) := box30328_17_gram175_run64Rows.map Grid.ofRows
private theorem box30328_17_gram175_run64_eq : (box30328_17_gram175_run32.bind (run row30328Orientation.signs 8 0x63b86587876560738653637087306520)) = box30328_17_gram175_run64 := by decide +kernel

private theorem box30328_17_gram175_run : box30328_17_gram174_left.bind (run row30328Orientation.signs 72 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b05286a0b2a072a08073a853a672a8b78753a3725310321053b7b370317031b76072b052b071a051a1b071b0b3a0b2a072a0a372a072b052b271b07171b072a032a0) = box30328_17_gram175_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b05286a0b2a072a08073a853a672a8b78753a3725310321053b7b370317031b76072b052b071a051a1b071b0b3a0b2a072a0a372a072b052b271b07171b072a032a0 box30328_17_gram175_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b052 box30328_17_gram175_run32_eq (box30328_17_gram175_run64_eq))

private def box30328_17_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram175_run64 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram175_left : Option (Grid 12) := box30328_17_gram175_leftRows.map Grid.ofRows
private theorem box30328_17_gram175_left_eq : splitChild? row30328Orientation.signs box30328_17_gram175_run64 0 0 0 5 (149506922515527) false = box30328_17_gram175_left := by decide +kernel

private def box30328_17_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram175_run64 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram175_right : Option (Grid 12) := box30328_17_gram175_rightRows.map Grid.ofRows
private theorem box30328_17_gram175_right_eq : splitChild? row30328Orientation.signs box30328_17_gram175_run64 0 0 0 5 (149506922515527) true = box30328_17_gram175_right := by decide +kernel

private def box30328_17_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram175_left.bind (run row30328Orientation.signs 3 0x706360526370))).map Grid.toRows)
private def box30328_17_gram176_run0 : Option (Grid 12) := box30328_17_gram176_run0Rows.map Grid.ofRows
private theorem box30328_17_gram176_run0_eq : (box30328_17_gram175_left.bind (run row30328Orientation.signs 3 0x706360526370)) = box30328_17_gram176_run0 := by decide +kernel

private theorem box30328_17_gram176_run : box30328_17_gram175_left.bind (run row30328Orientation.signs 3 0x706360526370) = box30328_17_gram176_run0 :=
  box30328_17_gram176_run0_eq

def box30328_17_gram176 : Tree 12 := .close 3 0x706360526370
private theorem box30328_17_gram176_checked : box30328_17_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram176_run (by decide +kernel)

private def box30328_17_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram175_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_17_gram177_run0 : Option (Grid 12) := box30328_17_gram177_run0Rows.map Grid.ofRows
private theorem box30328_17_gram177_run0_eq : (box30328_17_gram175_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_17_gram177_run0 := by decide +kernel

private theorem box30328_17_gram177_run : box30328_17_gram175_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_17_gram177_run0 :=
  box30328_17_gram177_run0_eq

def box30328_17_gram177 : Tree 12 := .close 1 0x6052
private theorem box30328_17_gram177_checked : box30328_17_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram177_run (by decide +kernel)

def box30328_17_gram175 : Tree 12 := .split 72 0x63b8658787656073865363708730652063b8607386538052653263b882b665a386538670873063b865a380528670873063b882b68673807387538052823063b853b782b68673b370637063b86072b05286a0b2a072a08073a853a672a8b78753a3725310321053b7b370317031b76072b052b071a051a1b071b0b3a0b2a072a0a372a072b052b271b07171b072a032a0 0 5 (149506922515527) box30328_17_gram176 box30328_17_gram177
private theorem box30328_17_gram175_checked : box30328_17_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram174_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram175_run box30328_17_gram175_left_eq box30328_17_gram175_right_eq box30328_17_gram176_checked box30328_17_gram177_checked

private def box30328_17_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram174_right.bind (run row30328Orientation.signs 12 0xa0b5a372b052a051a1b0b2a032a0b073a372b3a032a07230))).map Grid.toRows)
private def box30328_17_gram178_run0 : Option (Grid 12) := box30328_17_gram178_run0Rows.map Grid.ofRows
private theorem box30328_17_gram178_run0_eq : (box30328_17_gram174_right.bind (run row30328Orientation.signs 12 0xa0b5a372b052a051a1b0b2a032a0b073a372b3a032a07230)) = box30328_17_gram178_run0 := by decide +kernel

private theorem box30328_17_gram178_run : box30328_17_gram174_right.bind (run row30328Orientation.signs 12 0xa0b5a372b052a051a1b0b2a032a0b073a372b3a032a07230) = box30328_17_gram178_run0 :=
  box30328_17_gram178_run0_eq

private def box30328_17_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram178_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram178_left : Option (Grid 12) := box30328_17_gram178_leftRows.map Grid.ofRows
private theorem box30328_17_gram178_left_eq : splitChild? row30328Orientation.signs box30328_17_gram178_run0 0 0 0 5 (149506922515527) false = box30328_17_gram178_left := by decide +kernel

private def box30328_17_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram178_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram178_right : Option (Grid 12) := box30328_17_gram178_rightRows.map Grid.ofRows
private theorem box30328_17_gram178_right_eq : splitChild? row30328Orientation.signs box30328_17_gram178_run0 0 0 0 5 (149506922515527) true = box30328_17_gram178_right := by decide +kernel

private def box30328_17_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram178_left.bind (run row30328Orientation.signs 18 0x8230a8b78073875353103210b3703170b073317271b072a032a03120b052a051b3a02150))).map Grid.toRows)
private def box30328_17_gram179_run0 : Option (Grid 12) := box30328_17_gram179_run0Rows.map Grid.ofRows
private theorem box30328_17_gram179_run0_eq : (box30328_17_gram178_left.bind (run row30328Orientation.signs 18 0x8230a8b78073875353103210b3703170b073317271b072a032a03120b052a051b3a02150)) = box30328_17_gram179_run0 := by decide +kernel

private theorem box30328_17_gram179_run : box30328_17_gram178_left.bind (run row30328Orientation.signs 18 0x8230a8b78073875353103210b3703170b073317271b072a032a03120b052a051b3a02150) = box30328_17_gram179_run0 :=
  box30328_17_gram179_run0_eq

private def box30328_17_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram179_run0 0 0 5 7 (-174877220190305) false).map Grid.toRows)
private def box30328_17_gram179_left : Option (Grid 12) := box30328_17_gram179_leftRows.map Grid.ofRows
private theorem box30328_17_gram179_left_eq : splitChild? row30328Orientation.signs box30328_17_gram179_run0 0 0 5 7 (-174877220190305) false = box30328_17_gram179_left := by decide +kernel

private def box30328_17_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram179_run0 0 0 5 7 (-174877220190305) true).map Grid.toRows)
private def box30328_17_gram179_right : Option (Grid 12) := box30328_17_gram179_rightRows.map Grid.ofRows
private theorem box30328_17_gram179_right_eq : splitChild? row30328Orientation.signs box30328_17_gram179_run0 0 0 5 7 (-174877220190305) true = box30328_17_gram179_right := by decide +kernel

private def box30328_17_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram179_left.bind (run row30328Orientation.signs 24 0x652060b880b6658380736372876286a032a0a0b5b0a5ba7582a38073a8538753a2538253a6726572a372607253707250))).map Grid.toRows)
private def box30328_17_gram180_run0 : Option (Grid 12) := box30328_17_gram180_run0Rows.map Grid.ofRows
private theorem box30328_17_gram180_run0_eq : (box30328_17_gram179_left.bind (run row30328Orientation.signs 24 0x652060b880b6658380736372876286a032a0a0b5b0a5ba7582a38073a8538753a2538253a6726572a372607253707250)) = box30328_17_gram180_run0 := by decide +kernel

private theorem box30328_17_gram180_run : box30328_17_gram179_left.bind (run row30328Orientation.signs 24 0x652060b880b6658380736372876286a032a0a0b5b0a5ba7582a38073a8538753a2538253a6726572a372607253707250) = box30328_17_gram180_run0 :=
  box30328_17_gram180_run0_eq

def box30328_17_gram180 : Tree 12 := .close 24 0x652060b880b6658380736372876286a032a0a0b5b0a5ba7582a38073a8538753a2538253a6726572a372607253707250
private theorem box30328_17_gram180_checked : box30328_17_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram180_run (by decide +kernel)

private def box30328_17_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram179_right.bind (run row30328Orientation.signs 25 0x652060b880b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372607253b772b5))).map Grid.toRows)
private def box30328_17_gram181_run0 : Option (Grid 12) := box30328_17_gram181_run0Rows.map Grid.ofRows
private theorem box30328_17_gram181_run0_eq : (box30328_17_gram179_right.bind (run row30328Orientation.signs 25 0x652060b880b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372607253b772b5)) = box30328_17_gram181_run0 := by decide +kernel

private theorem box30328_17_gram181_run : box30328_17_gram179_right.bind (run row30328Orientation.signs 25 0x652060b880b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372607253b772b5) = box30328_17_gram181_run0 :=
  box30328_17_gram181_run0_eq

def box30328_17_gram181 : Tree 12 := .close 25 0x652060b880b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372607253b772b5
private theorem box30328_17_gram181_checked : box30328_17_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram181_run (by decide +kernel)

def box30328_17_gram179 : Tree 12 := .split 18 0x8230a8b78073875353103210b3703170b073317271b072a032a03120b052a051b3a02150 5 7 (-174877220190305) box30328_17_gram180 box30328_17_gram181
private theorem box30328_17_gram179_checked : box30328_17_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram179_run box30328_17_gram179_left_eq box30328_17_gram179_right_eq box30328_17_gram180_checked box30328_17_gram181_checked

private def box30328_17_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram178_right.bind (run row30328Orientation.signs 32 0x807387628052825082b6807386728762805282b68753825386a053103210a0b5a853a372605231708230a8b780738753a6726572317253703270725071502150))).map Grid.toRows)
private def box30328_17_gram182_run0 : Option (Grid 12) := box30328_17_gram182_run0Rows.map Grid.ofRows
private theorem box30328_17_gram182_run0_eq : (box30328_17_gram178_right.bind (run row30328Orientation.signs 32 0x807387628052825082b6807386728762805282b68753825386a053103210a0b5a853a372605231708230a8b780738753a6726572317253703270725071502150)) = box30328_17_gram182_run0 := by decide +kernel

private theorem box30328_17_gram182_run : box30328_17_gram178_right.bind (run row30328Orientation.signs 32 0x807387628052825082b6807386728762805282b68753825386a053103210a0b5a853a372605231708230a8b780738753a6726572317253703270725071502150) = box30328_17_gram182_run0 :=
  box30328_17_gram182_run0_eq

def box30328_17_gram182 : Tree 12 := .close 32 0x807387628052825082b6807386728762805282b68753825386a053103210a0b5a853a372605231708230a8b780738753a6726572317253703270725071502150
private theorem box30328_17_gram182_checked : box30328_17_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram178_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram182_run (by decide +kernel)

def box30328_17_gram178 : Tree 12 := .split 12 0xa0b5a372b052a051a1b0b2a032a0b073a372b3a032a07230 0 5 (149506922515527) box30328_17_gram179 box30328_17_gram182
private theorem box30328_17_gram178_checked : box30328_17_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram174_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram178_run box30328_17_gram178_left_eq box30328_17_gram178_right_eq box30328_17_gram179_checked box30328_17_gram182_checked

def box30328_17_gram174 : Tree 12 := .split 33 0xa37232a072b5a0b571a5a3726372b052a051a1b0b2a072a032a0a37072b5a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram175 box30328_17_gram178
private theorem box30328_17_gram174_checked : box30328_17_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram174_run box30328_17_gram174_left_eq box30328_17_gram174_right_eq box30328_17_gram175_checked box30328_17_gram178_checked

def box30328_17_gram168 : Tree 12 := .split 1 0x2150 5 7 (-185622415560506) box30328_17_gram169 box30328_17_gram174
theorem box30328_17_gram168_checked : box30328_17_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram168_run box30328_17_gram168_left_eq box30328_17_gram168_right_eq box30328_17_gram169_checked box30328_17_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
