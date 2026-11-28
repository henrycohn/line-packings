module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.Bounds

/-! # Gram checks for row 21998 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_7_gram28_run : box21998_7_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_7_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_7_gram2_right

private def box21998_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram2_right 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box21998_7_gram28_left : Option (Grid 12) := box21998_7_gram28_leftRows.map Grid.ofRows
private theorem box21998_7_gram28_left_eq : splitChild? row21998Orientation.signs box21998_7_gram2_right 0 0 0 8 (161441581636485) false = box21998_7_gram28_left := by decide +kernel

private def box21998_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram2_right 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box21998_7_gram28_right : Option (Grid 12) := box21998_7_gram28_rightRows.map Grid.ofRows
private theorem box21998_7_gram28_right_eq : splitChild? row21998Orientation.signs box21998_7_gram2_right 0 0 0 8 (161441581636485) true = box21998_7_gram28_right := by decide +kernel

private def box21998_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram28_left.bind (run row21998Orientation.signs 10 0x8231218081208210321021858521218082308510))).map Grid.toRows)
private def box21998_7_gram29_run0 : Option (Grid 12) := box21998_7_gram29_run0Rows.map Grid.ofRows
private theorem box21998_7_gram29_run0_eq : (box21998_7_gram28_left.bind (run row21998Orientation.signs 10 0x8231218081208210321021858521218082308510)) = box21998_7_gram29_run0 := by decide +kernel

private theorem box21998_7_gram29_run : box21998_7_gram28_left.bind (run row21998Orientation.signs 10 0x8231218081208210321021858521218082308510) = box21998_7_gram29_run0 :=
  box21998_7_gram29_run0_eq

def box21998_7_gram29 : Tree 12 := .close 10 0x8231218081208210321021858521218082308510
private theorem box21998_7_gram29_checked : box21998_7_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram29_run (by decide +kernel)

private def box21998_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram28_right.bind (run row21998Orientation.signs 1 0x9180))).map Grid.toRows)
private def box21998_7_gram30_run0 : Option (Grid 12) := box21998_7_gram30_run0Rows.map Grid.ofRows
private theorem box21998_7_gram30_run0_eq : (box21998_7_gram28_right.bind (run row21998Orientation.signs 1 0x9180)) = box21998_7_gram30_run0 := by decide +kernel

private theorem box21998_7_gram30_run : box21998_7_gram28_right.bind (run row21998Orientation.signs 1 0x9180) = box21998_7_gram30_run0 :=
  box21998_7_gram30_run0_eq

private def box21998_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram30_run0 0 0 2 8 (155668616404968) false).map Grid.toRows)
private def box21998_7_gram30_left : Option (Grid 12) := box21998_7_gram30_leftRows.map Grid.ofRows
private theorem box21998_7_gram30_left_eq : splitChild? row21998Orientation.signs box21998_7_gram30_run0 0 0 2 8 (155668616404968) false = box21998_7_gram30_left := by decide +kernel

private def box21998_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram30_run0 0 0 2 8 (155668616404968) true).map Grid.toRows)
private def box21998_7_gram30_right : Option (Grid 12) := box21998_7_gram30_rightRows.map Grid.ofRows
private theorem box21998_7_gram30_right_eq : splitChild? row21998Orientation.signs box21998_7_gram30_run0 0 0 2 8 (155668616404968) true = box21998_7_gram30_right := by decide +kernel

private def box21998_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram30_left.bind (run row21998Orientation.signs 3 0x97837382b832))).map Grid.toRows)
private def box21998_7_gram31_run0 : Option (Grid 12) := box21998_7_gram31_run0Rows.map Grid.ofRows
private theorem box21998_7_gram31_run0_eq : (box21998_7_gram30_left.bind (run row21998Orientation.signs 3 0x97837382b832)) = box21998_7_gram31_run0 := by decide +kernel

private theorem box21998_7_gram31_run : box21998_7_gram30_left.bind (run row21998Orientation.signs 3 0x97837382b832) = box21998_7_gram31_run0 :=
  box21998_7_gram31_run0_eq

private def box21998_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram31_run0 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box21998_7_gram31_left : Option (Grid 12) := box21998_7_gram31_leftRows.map Grid.ofRows
private theorem box21998_7_gram31_left_eq : splitChild? row21998Orientation.signs box21998_7_gram31_run0 0 0 0 8 (184092476015230) false = box21998_7_gram31_left := by decide +kernel

private def box21998_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram31_run0 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box21998_7_gram31_right : Option (Grid 12) := box21998_7_gram31_rightRows.map Grid.ofRows
private theorem box21998_7_gram31_right_eq : splitChild? row21998Orientation.signs box21998_7_gram31_run0 0 0 0 8 (184092476015230) true = box21998_7_gram31_right := by decide +kernel

private def box21998_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram31_left.bind (run row21998Orientation.signs 32 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b05185215321219094603210b198718521537382b13240919281b851852153212190946091303210b198b0939083b853b25321537082b13292813251853185215321918021808130))).map Grid.toRows)
private def box21998_7_gram32_run0 : Option (Grid 12) := box21998_7_gram32_run0Rows.map Grid.ofRows
private theorem box21998_7_gram32_run0_eq : (box21998_7_gram31_left.bind (run row21998Orientation.signs 32 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b05185215321219094603210b198718521537382b13240919281b851852153212190946091303210b198b0939083b853b25321537082b13292813251853185215321918021808130)) = box21998_7_gram32_run0 := by decide +kernel

private def box21998_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram32_run0.bind (run row21998Orientation.signs 31 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b051852153212190))).map Grid.toRows)
private def box21998_7_gram32_run32 : Option (Grid 12) := box21998_7_gram32_run32Rows.map Grid.ofRows
private theorem box21998_7_gram32_run32_eq : (box21998_7_gram32_run0.bind (run row21998Orientation.signs 31 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b051852153212190)) = box21998_7_gram32_run32 := by decide +kernel

private theorem box21998_7_gram32_run : box21998_7_gram31_left.bind (run row21998Orientation.signs 63 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b05185215321219094603210b198718521537382b13240919281b851852153212190946091303210b198b0939083b853b25321537082b13292813251853185215321918021808130) = box21998_7_gram32_run32 :=
  run_from_eq row21998Orientation.signs 32 31 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b05185215321219094603210b198718521537382b13240919281b851852153212190946091303210b198b0939083b853b25321537082b13292813251853185215321918021808130 box21998_7_gram32_run0_eq (box21998_7_gram32_run32_eq)

def box21998_7_gram32 : Tree 12 := .close 63 0x9187719497817490719094709460974074ba7153b732703240919781b4907190946032107385b2537153215373827532709140919781b05185215321219094603210b198718521537382b13240919281b851852153212190946091303210b198b0939083b853b25321537082b13292813251853185215321918021808130
private theorem box21998_7_gram32_checked : box21998_7_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram32_run (by decide +kernel)

private def box21998_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram31_right.bind (run row21998Orientation.signs 4 0x9130908381308410))).map Grid.toRows)
private def box21998_7_gram33_run0 : Option (Grid 12) := box21998_7_gram33_run0Rows.map Grid.ofRows
private theorem box21998_7_gram33_run0_eq : (box21998_7_gram31_right.bind (run row21998Orientation.signs 4 0x9130908381308410)) = box21998_7_gram33_run0 := by decide +kernel

private theorem box21998_7_gram33_run : box21998_7_gram31_right.bind (run row21998Orientation.signs 4 0x9130908381308410) = box21998_7_gram33_run0 :=
  box21998_7_gram33_run0_eq

private def box21998_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram33_run0 0 0 2 8 (133248280582936) false).map Grid.toRows)
private def box21998_7_gram33_left : Option (Grid 12) := box21998_7_gram33_leftRows.map Grid.ofRows
private theorem box21998_7_gram33_left_eq : splitChild? row21998Orientation.signs box21998_7_gram33_run0 0 0 2 8 (133248280582936) false = box21998_7_gram33_left := by decide +kernel

private def box21998_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram33_run0 0 0 2 8 (133248280582936) true).map Grid.toRows)
private def box21998_7_gram33_right : Option (Grid 12) := box21998_7_gram33_rightRows.map Grid.ofRows
private theorem box21998_7_gram33_right_eq : splitChild? row21998Orientation.signs box21998_7_gram33_run0 0 0 2 8 (133248280582936) true = box21998_7_gram33_right := by decide +kernel

private theorem box21998_7_gram34_run : box21998_7_gram33_left.bind (run row21998Orientation.signs 0 0x0) = box21998_7_gram33_left :=
  run_from_zero row21998Orientation.signs 0 box21998_7_gram33_left

private def box21998_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram33_left 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box21998_7_gram34_left : Option (Grid 12) := box21998_7_gram34_leftRows.map Grid.ofRows
private theorem box21998_7_gram34_left_eq : splitChild? row21998Orientation.signs box21998_7_gram33_left 0 0 0 8 (195417923204603) false = box21998_7_gram34_left := by decide +kernel

private def box21998_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram33_left 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box21998_7_gram34_right : Option (Grid 12) := box21998_7_gram34_rightRows.map Grid.ofRows
private theorem box21998_7_gram34_right_eq : splitChild? row21998Orientation.signs box21998_7_gram33_left 0 0 0 8 (195417923204603) true = box21998_7_gram34_right := by decide +kernel

private def box21998_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram34_left.bind (run row21998Orientation.signs 32 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460b198215384914091b85171909460b1984091978171909460753240919781b85194609130b1987185b0939183908373827082b832853185215321328021808130))).map Grid.toRows)
private def box21998_7_gram35_run0 : Option (Grid 12) := box21998_7_gram35_run0Rows.map Grid.ofRows
private theorem box21998_7_gram35_run0_eq : (box21998_7_gram34_left.bind (run row21998Orientation.signs 32 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460b198215384914091b85171909460b1984091978171909460753240919781b85194609130b1987185b0939183908373827082b832853185215321328021808130)) = box21998_7_gram35_run0 := by decide +kernel

private def box21998_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram35_run0.bind (run row21998Orientation.signs 32 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460))).map Grid.toRows)
private def box21998_7_gram35_run32 : Option (Grid 12) := box21998_7_gram35_run32Rows.map Grid.ofRows
private theorem box21998_7_gram35_run32_eq : (box21998_7_gram35_run0.bind (run row21998Orientation.signs 32 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460)) = box21998_7_gram35_run32 := by decide +kernel

private def box21998_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram35_run32.bind (run row21998Orientation.signs 29 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b4909460))).map Grid.toRows)
private def box21998_7_gram35_run64 : Option (Grid 12) := box21998_7_gram35_run64Rows.map Grid.ofRows
private theorem box21998_7_gram35_run64_eq : (box21998_7_gram35_run32.bind (run row21998Orientation.signs 29 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b4909460)) = box21998_7_gram35_run64 := by decide +kernel

private theorem box21998_7_gram35_run : box21998_7_gram34_left.bind (run row21998Orientation.signs 93 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460b198215384914091b85171909460b1984091978171909460753240919781b85194609130b1987185b0939183908373827082b832853185215321328021808130) = box21998_7_gram35_run64 :=
  run_from_eq row21998Orientation.signs 32 61 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460b198215384914091b85171909460b1984091978171909460753240919781b85194609130b1987185b0939183908373827082b832853185215321328021808130 box21998_7_gram35_run0_eq (run_from_eq row21998Orientation.signs 32 29 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460 box21998_7_gram35_run32_eq (box21998_7_gram35_run64_eq))

def box21998_7_gram35 : Tree 12 := .close 93 0x847171908420812074ba42872187429671a4a1b2a1827091409197819471b49074909460921074baa28771948491409197819471a841b490946074baa1b584757194a5748491409194715471b051b4907490946074bab198b73240919781b490719094607185b2532153409197815481b851b051852153219460b198215384914091b85171909460b1984091978171909460753240919781b85194609130b1987185b0939183908373827082b832853185215321328021808130
private theorem box21998_7_gram35_checked : box21998_7_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram35_run (by decide +kernel)

private def box21998_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram34_right.bind (run row21998Orientation.signs 19 0x7691849197817190946071858691439140919781719061909460913090837082853232808130))).map Grid.toRows)
private def box21998_7_gram36_run0 : Option (Grid 12) := box21998_7_gram36_run0Rows.map Grid.ofRows
private theorem box21998_7_gram36_run0_eq : (box21998_7_gram34_right.bind (run row21998Orientation.signs 19 0x7691849197817190946071858691439140919781719061909460913090837082853232808130)) = box21998_7_gram36_run0 := by decide +kernel

private theorem box21998_7_gram36_run : box21998_7_gram34_right.bind (run row21998Orientation.signs 19 0x7691849197817190946071858691439140919781719061909460913090837082853232808130) = box21998_7_gram36_run0 :=
  box21998_7_gram36_run0_eq

private def box21998_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram36_run0 0 0 2 8 (122038112671920) false).map Grid.toRows)
private def box21998_7_gram36_left : Option (Grid 12) := box21998_7_gram36_leftRows.map Grid.ofRows
private theorem box21998_7_gram36_left_eq : splitChild? row21998Orientation.signs box21998_7_gram36_run0 0 0 2 8 (122038112671920) false = box21998_7_gram36_left := by decide +kernel

private def box21998_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram36_run0 0 0 2 8 (122038112671920) true).map Grid.toRows)
private def box21998_7_gram36_right : Option (Grid 12) := box21998_7_gram36_rightRows.map Grid.ofRows
private theorem box21998_7_gram36_right_eq : splitChild? row21998Orientation.signs box21998_7_gram36_run0 0 0 2 8 (122038112671920) true = box21998_7_gram36_right := by decide +kernel

private def box21998_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram36_left.bind (run row21998Orientation.signs 14 0x74ba74919781b490719094606072b732b051b198768273827082b832))).map Grid.toRows)
private def box21998_7_gram37_run0 : Option (Grid 12) := box21998_7_gram37_run0Rows.map Grid.ofRows
private theorem box21998_7_gram37_run0_eq : (box21998_7_gram36_left.bind (run row21998Orientation.signs 14 0x74ba74919781b490719094606072b732b051b198768273827082b832)) = box21998_7_gram37_run0 := by decide +kernel

private theorem box21998_7_gram37_run : box21998_7_gram36_left.bind (run row21998Orientation.signs 14 0x74ba74919781b490719094606072b732b051b198768273827082b832) = box21998_7_gram37_run0 :=
  box21998_7_gram37_run0_eq

def box21998_7_gram37 : Tree 12 := .close 14 0x74ba74919781b490719094606072b732b051b198768273827082b832
private theorem box21998_7_gram37_checked : box21998_7_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram37_run (by decide +kernel)

private def box21998_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram36_right.bind (run row21998Orientation.signs 32 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b732978192815371a94171902190a19771852185b253978192815371a941852171902190a197718521857532978154819281852171902190738270829281a94132802180))).map Grid.toRows)
private def box21998_7_gram38_run0 : Option (Grid 12) := box21998_7_gram38_run0Rows.map Grid.ofRows
private theorem box21998_7_gram38_run0_eq : (box21998_7_gram36_right.bind (run row21998Orientation.signs 32 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b732978192815371a94171902190a19771852185b253978192815371a941852171902190a197718521857532978154819281852171902190738270829281a94132802180)) = box21998_7_gram38_run0 := by decide +kernel

private def box21998_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram38_run0.bind (run row21998Orientation.signs 32 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b7329781))).map Grid.toRows)
private def box21998_7_gram38_run32 : Option (Grid 12) := box21998_7_gram38_run32Rows.map Grid.ofRows
private theorem box21998_7_gram38_run32_eq : (box21998_7_gram38_run0.bind (run row21998Orientation.signs 32 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b7329781)) = box21998_7_gram38_run32 := by decide +kernel

private def box21998_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram38_run32.bind (run row21998Orientation.signs 3 0x847554818475))).map Grid.toRows)
private def box21998_7_gram38_run64 : Option (Grid 12) := box21998_7_gram38_run64Rows.map Grid.ofRows
private theorem box21998_7_gram38_run64_eq : (box21998_7_gram38_run32.bind (run row21998Orientation.signs 3 0x847554818475)) = box21998_7_gram38_run64 := by decide +kernel

private theorem box21998_7_gram38_run : box21998_7_gram36_right.bind (run row21998Orientation.signs 67 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b732978192815371a94171902190a19771852185b253978192815371a941852171902190a197718521857532978154819281852171902190738270829281a94132802180) = box21998_7_gram38_run64 :=
  run_from_eq row21998Orientation.signs 32 35 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b732978192815371a94171902190a19771852185b253978192815371a941852171902190a197718521857532978154819281852171902190738270829281a94132802180 box21998_7_gram38_run0_eq (run_from_eq row21998Orientation.signs 32 3 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b7329781 box21998_7_gram38_run32_eq (box21998_7_gram38_run64_eq))

private def box21998_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram38_run64 0 0 0 8 (201080646799289) false).map Grid.toRows)
private def box21998_7_gram38_left : Option (Grid 12) := box21998_7_gram38_leftRows.map Grid.ofRows
private theorem box21998_7_gram38_left_eq : splitChild? row21998Orientation.signs box21998_7_gram38_run64 0 0 0 8 (201080646799289) false = box21998_7_gram38_left := by decide +kernel

private def box21998_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram38_run64 0 0 0 8 (201080646799289) true).map Grid.toRows)
private def box21998_7_gram38_right : Option (Grid 12) := box21998_7_gram38_rightRows.map Grid.ofRows
private theorem box21998_7_gram38_right_eq : splitChild? row21998Orientation.signs box21998_7_gram38_run64 0 0 0 8 (201080646799289) true = box21998_7_gram38_right := by decide +kernel

private def box21998_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram38_left.bind (run row21998Orientation.signs 32 0xb7a3b793a3b2b3a2a392a32197baa2879281a971a841a341719097809130a197738571852185847591839083b25371827082b7327532849197815481852153213280218081308520))).map Grid.toRows)
private def box21998_7_gram39_run0 : Option (Grid 12) := box21998_7_gram39_run0Rows.map Grid.ofRows
private theorem box21998_7_gram39_run0_eq : (box21998_7_gram38_left.bind (run row21998Orientation.signs 32 0xb7a3b793a3b2b3a2a392a32197baa2879281a971a841a341719097809130a197738571852185847591839083b25371827082b7327532849197815481852153213280218081308520)) = box21998_7_gram39_run0 := by decide +kernel

private def box21998_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram39_run0.bind (run row21998Orientation.signs 4 0xb7a3b793a3b2b3a2))).map Grid.toRows)
private def box21998_7_gram39_run32 : Option (Grid 12) := box21998_7_gram39_run32Rows.map Grid.ofRows
private theorem box21998_7_gram39_run32_eq : (box21998_7_gram39_run0.bind (run row21998Orientation.signs 4 0xb7a3b793a3b2b3a2)) = box21998_7_gram39_run32 := by decide +kernel

private theorem box21998_7_gram39_run : box21998_7_gram38_left.bind (run row21998Orientation.signs 36 0xb7a3b793a3b2b3a2a392a32197baa2879281a971a841a341719097809130a197738571852185847591839083b25371827082b7327532849197815481852153213280218081308520) = box21998_7_gram39_run32 :=
  run_from_eq row21998Orientation.signs 32 4 0xb7a3b793a3b2b3a2a392a32197baa2879281a971a841a341719097809130a197738571852185847591839083b25371827082b7327532849197815481852153213280218081308520 box21998_7_gram39_run0_eq (box21998_7_gram39_run32_eq)

def box21998_7_gram39 : Tree 12 := .close 36 0xb7a3b793a3b2b3a2a392a32197baa2879281a971a841a341719097809130a197738571852185847591839083b25371827082b7327532849197815481852153213280218081308520
private theorem box21998_7_gram39_checked : box21998_7_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram39_run (by decide +kernel)

private def box21998_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram38_right.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781548153819281a841a3418521719061902190978074baa1977185218584759183908373827082b732753284919781548192818521719097807380328021808130))).map Grid.toRows)
private def box21998_7_gram40_run0 : Option (Grid 12) := box21998_7_gram40_run0Rows.map Grid.ofRows
private theorem box21998_7_gram40_run0_eq : (box21998_7_gram38_right.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781548153819281a841a3418521719061902190978074baa1977185218584759183908373827082b732753284919781548192818521719097807380328021808130)) = box21998_7_gram40_run0 := by decide +kernel

private def box21998_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram40_run0.bind (run row21998Orientation.signs 28 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781))).map Grid.toRows)
private def box21998_7_gram40_run32 : Option (Grid 12) := box21998_7_gram40_run32Rows.map Grid.ofRows
private theorem box21998_7_gram40_run32_eq : (box21998_7_gram40_run0.bind (run row21998Orientation.signs 28 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781)) = box21998_7_gram40_run32 := by decide +kernel

private theorem box21998_7_gram40_run : box21998_7_gram38_right.bind (run row21998Orientation.signs 60 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781548153819281a841a3418521719061902190978074baa1977185218584759183908373827082b732753284919781548192818521719097807380328021808130) = box21998_7_gram40_run32 :=
  run_from_eq row21998Orientation.signs 32 28 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781548153819281a841a3418521719061902190978074baa1977185218584759183908373827082b732753284919781548192818521719097807380328021808130 box21998_7_gram40_run0_eq (box21998_7_gram40_run32_eq)

def box21998_7_gram40 : Tree 12 := .close 60 0x40a940a550a4a094a054a5b3a573a073a9b2a3b2a072409194815481538192818521a321502121909460a2878475b2536072753276919781548153819281a841a3418521719061902190978074baa1977185218584759183908373827082b732753284919781548192818521719097807380328021808130
private theorem box21998_7_gram40_checked : box21998_7_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram40_run (by decide +kernel)

def box21998_7_gram38 : Tree 12 := .split 67 0x8475548184755481a94185212190a197847554819281a941852174baa1978475b732219074bab253b7329781928154715371a941852174907190219074baa197b253b732978192815371a94171902190a19771852185b253978192815371a941852171902190a197718521857532978154819281852171902190738270829281a94132802180 0 8 (201080646799289) box21998_7_gram39 box21998_7_gram40
private theorem box21998_7_gram38_checked : box21998_7_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram38_run box21998_7_gram38_left_eq box21998_7_gram38_right_eq box21998_7_gram39_checked box21998_7_gram40_checked

def box21998_7_gram36 : Tree 12 := .split 19 0x7691849197817190946071858691439140919781719061909460913090837082853232808130 2 8 (122038112671920) box21998_7_gram37 box21998_7_gram38
private theorem box21998_7_gram36_checked : box21998_7_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram36_run box21998_7_gram36_left_eq box21998_7_gram36_right_eq box21998_7_gram37_checked box21998_7_gram38_checked

def box21998_7_gram34 : Tree 12 := .split 0 0x0 0 8 (195417923204603) box21998_7_gram35 box21998_7_gram36
private theorem box21998_7_gram34_checked : box21998_7_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram34_run box21998_7_gram34_left_eq box21998_7_gram34_right_eq box21998_7_gram35_checked box21998_7_gram36_checked

private def box21998_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram33_right.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b0926052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082853292812180))).map Grid.toRows)
private def box21998_7_gram41_run0 : Option (Grid 12) := box21998_7_gram41_run0Rows.map Grid.ofRows
private theorem box21998_7_gram41_run0_eq : (box21998_7_gram33_right.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b0926052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082853292812180)) = box21998_7_gram41_run0 := by decide +kernel

private def box21998_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram41_run0.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b092))).map Grid.toRows)
private def box21998_7_gram41_run32 : Option (Grid 12) := box21998_7_gram41_run32Rows.map Grid.ofRows
private theorem box21998_7_gram41_run32_eq : (box21998_7_gram41_run0.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b092)) = box21998_7_gram41_run32 := by decide +kernel

private def box21998_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram41_run32.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b7329732))).map Grid.toRows)
private def box21998_7_gram41_run64 : Option (Grid 12) := box21998_7_gram41_run64Rows.map Grid.ofRows
private theorem box21998_7_gram41_run64_eq : (box21998_7_gram41_run32.bind (run row21998Orientation.signs 32 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b7329732)) = box21998_7_gram41_run64 := by decide +kernel

private def box21998_7_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram41_run64.bind (run row21998Orientation.signs 7 0x218771a4a17474baa1b574858475))).map Grid.toRows)
private def box21998_7_gram41_run96 : Option (Grid 12) := box21998_7_gram41_run96Rows.map Grid.ofRows
private theorem box21998_7_gram41_run96_eq : (box21998_7_gram41_run64.bind (run row21998Orientation.signs 7 0x218771a4a17474baa1b574858475)) = box21998_7_gram41_run96 := by decide +kernel

private theorem box21998_7_gram41_run : box21998_7_gram33_right.bind (run row21998Orientation.signs 103 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b0926052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082853292812180) = box21998_7_gram41_run96 :=
  run_from_eq row21998Orientation.signs 32 71 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b0926052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082853292812180 box21998_7_gram41_run0_eq (run_from_eq row21998Orientation.signs 32 39 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b092 box21998_7_gram41_run32_eq (run_from_eq row21998Orientation.signs 32 7 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b7329732 box21998_7_gram41_run64_eq (box21998_7_gram41_run96_eq)))

def box21998_7_gram41 : Tree 12 := .close 103 0x218771a4a17474baa1b574858475a5745481b4907190946074ba74858475b0546052b7327532b1328491709140919781658194815481502171906190946074bab4a77485738584756052b732973285327532849140916581548161909460321074ba73858475b25371536052b7328532753240916581548153217490619021909460321074ba7385b253b192b0926052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082853292812180
private theorem box21998_7_gram41_checked : box21998_7_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram41_run (by decide +kernel)

def box21998_7_gram33 : Tree 12 := .split 4 0x9130908381308410 2 8 (133248280582936) box21998_7_gram34 box21998_7_gram41
private theorem box21998_7_gram33_checked : box21998_7_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram33_run box21998_7_gram33_left_eq box21998_7_gram33_right_eq box21998_7_gram34_checked box21998_7_gram41_checked

def box21998_7_gram31 : Tree 12 := .split 3 0x97837382b832 0 8 (184092476015230) box21998_7_gram32 box21998_7_gram33
private theorem box21998_7_gram31_checked : box21998_7_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram31_run box21998_7_gram31_left_eq box21998_7_gram31_right_eq box21998_7_gram32_checked box21998_7_gram33_checked

private def box21998_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram30_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281))).map Grid.toRows)
private def box21998_7_gram42_run0 : Option (Grid 12) := box21998_7_gram42_run0Rows.map Grid.ofRows
private theorem box21998_7_gram42_run0_eq : (box21998_7_gram30_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281)) = box21998_7_gram42_run0 := by decide +kernel

private theorem box21998_7_gram42_run : box21998_7_gram30_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281) = box21998_7_gram42_run0 :=
  box21998_7_gram42_run0_eq

def box21998_7_gram42 : Tree 12 := .close 6 0x908292102185853291329281
private theorem box21998_7_gram42_checked : box21998_7_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram42_run (by decide +kernel)

def box21998_7_gram30 : Tree 12 := .split 1 0x9180 2 8 (155668616404968) box21998_7_gram31 box21998_7_gram42
private theorem box21998_7_gram30_checked : box21998_7_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram30_run box21998_7_gram30_left_eq box21998_7_gram30_right_eq box21998_7_gram31_checked box21998_7_gram42_checked

def box21998_7_gram28 : Tree 12 := .split 0 0x0 0 8 (161441581636485) box21998_7_gram29 box21998_7_gram30
theorem box21998_7_gram28_checked : box21998_7_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram28_run box21998_7_gram28_left_eq box21998_7_gram28_right_eq box21998_7_gram29_checked box21998_7_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
