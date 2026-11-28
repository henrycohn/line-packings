module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6006 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6006_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6006Pattern row6006Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box6006_15_start : Option (Grid 12) := box6006_15_startRows.map Grid.ofRows
private theorem box6006_15_start_eq : (some (angleStart row6006Pattern row6006Cuts (209329421742506, 209698857649439))) = box6006_15_start := by decide +kernel

private def box6006_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_start.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b37474838743814332612130321043878374b4837483874321303210438798438743))).map Grid.toRows)
private def box6006_15_gram0_run0 : Option (Grid 12) := box6006_15_gram0_run0Rows.map Grid.ofRows
private theorem box6006_15_gram0_run0_eq : (box6006_15_start.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b37474838743814332612130321043878374b4837483874321303210438798438743)) = box6006_15_gram0_run0 := by decide +kernel

private def box6006_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram0_run0.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b37474838743814332612130321043878374))).map Grid.toRows)
private def box6006_15_gram0_run8 : Option (Grid 12) := box6006_15_gram0_run8Rows.map Grid.ofRows
private theorem box6006_15_gram0_run8_eq : (box6006_15_gram0_run0.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b37474838743814332612130321043878374)) = box6006_15_gram0_run8 := by decide +kernel

private def box6006_15_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram0_run8.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b374))).map Grid.toRows)
private def box6006_15_gram0_run16 : Option (Grid 12) := box6006_15_gram0_run16Rows.map Grid.ofRows
private theorem box6006_15_gram0_run16_eq : (box6006_15_gram0_run8.bind (run row6006Orientation.signs 8 0x40312130b3879387438793849874b374)) = box6006_15_gram0_run16 := by decide +kernel

private theorem box6006_15_gram0_run : box6006_15_start.bind (run row6006Orientation.signs 24 0x40312130b3879387438793849874b37474838743814332612130321043878374b4837483874321303210438798438743) = box6006_15_gram0_run16 :=
  run_from_eq row6006Orientation.signs 8 16 0x40312130b3879387438793849874b37474838743814332612130321043878374b4837483874321303210438798438743 box6006_15_gram0_run0_eq (run_from_eq row6006Orientation.signs 8 8 0x40312130b3879387438793849874b37474838743814332612130321043878374 box6006_15_gram0_run8_eq (box6006_15_gram0_run16_eq))

private def box6006_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_15_gram0_run16 0 0 3 9 (-123556939096910) false).map Grid.toRows)
private def box6006_15_gram0_left : Option (Grid 12) := box6006_15_gram0_leftRows.map Grid.ofRows
private theorem box6006_15_gram0_left_eq : splitChild? row6006Orientation.signs box6006_15_gram0_run16 0 0 3 9 (-123556939096910) false = box6006_15_gram0_left := by decide +kernel

private def box6006_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_15_gram0_run16 0 0 3 9 (-123556939096910) true).map Grid.toRows)
private def box6006_15_gram0_right : Option (Grid 12) := box6006_15_gram0_rightRows.map Grid.ofRows
private theorem box6006_15_gram0_right_eq : splitChild? row6006Orientation.signs box6006_15_gram0_run16 0 0 3 9 (-123556939096910) true = box6006_15_gram0_right := by decide +kernel

private def box6006_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram0_left.bind (run row6006Orientation.signs 8 0x32102130321082913261213032612130321075b4b48332612130b374b4839843326121303210))).map Grid.toRows)
private def box6006_15_gram1_run0 : Option (Grid 12) := box6006_15_gram1_run0Rows.map Grid.ofRows
private theorem box6006_15_gram1_run0_eq : (box6006_15_gram0_left.bind (run row6006Orientation.signs 8 0x32102130321082913261213032612130321075b4b48332612130b374b4839843326121303210)) = box6006_15_gram1_run0 := by decide +kernel

private def box6006_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram1_run0.bind (run row6006Orientation.signs 8 0x32102130321082913261213032612130321075b4b483))).map Grid.toRows)
private def box6006_15_gram1_run8 : Option (Grid 12) := box6006_15_gram1_run8Rows.map Grid.ofRows
private theorem box6006_15_gram1_run8_eq : (box6006_15_gram1_run0.bind (run row6006Orientation.signs 8 0x32102130321082913261213032612130321075b4b483)) = box6006_15_gram1_run8 := by decide +kernel

private def box6006_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram1_run8.bind (run row6006Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box6006_15_gram1_run16 : Option (Grid 12) := box6006_15_gram1_run16Rows.map Grid.ofRows
private theorem box6006_15_gram1_run16_eq : (box6006_15_gram1_run8.bind (run row6006Orientation.signs 3 0x321021303210)) = box6006_15_gram1_run16 := by decide +kernel

private theorem box6006_15_gram1_run : box6006_15_gram0_left.bind (run row6006Orientation.signs 19 0x32102130321082913261213032612130321075b4b48332612130b374b4839843326121303210) = box6006_15_gram1_run16 :=
  run_from_eq row6006Orientation.signs 8 11 0x32102130321082913261213032612130321075b4b48332612130b374b4839843326121303210 box6006_15_gram1_run0_eq (run_from_eq row6006Orientation.signs 8 3 0x32102130321082913261213032612130321075b4b483 box6006_15_gram1_run8_eq (box6006_15_gram1_run16_eq))

private def box6006_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_15_gram1_run16 0 0 3 9 (-150315342423430) false).map Grid.toRows)
private def box6006_15_gram1_left : Option (Grid 12) := box6006_15_gram1_leftRows.map Grid.ofRows
private theorem box6006_15_gram1_left_eq : splitChild? row6006Orientation.signs box6006_15_gram1_run16 0 0 3 9 (-150315342423430) false = box6006_15_gram1_left := by decide +kernel

private def box6006_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_15_gram1_run16 0 0 3 9 (-150315342423430) true).map Grid.toRows)
private def box6006_15_gram1_right : Option (Grid 12) := box6006_15_gram1_rightRows.map Grid.ofRows
private theorem box6006_15_gram1_right_eq : splitChild? row6006Orientation.signs box6006_15_gram1_run16 0 0 3 9 (-150315342423430) true = box6006_15_gram1_right := by decide +kernel

private def box6006_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram1_left.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130a798b987839632969286a894a3949843))).map Grid.toRows)
private def box6006_15_gram2_run0 : Option (Grid 12) := box6006_15_gram2_run0Rows.map Grid.ofRows
private theorem box6006_15_gram2_run0_eq : (box6006_15_gram1_left.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130a798b987839632969286a894a3949843)) = box6006_15_gram2_run0 := by decide +kernel

private def box6006_15_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram2_run0.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130))).map Grid.toRows)
private def box6006_15_gram2_run8 : Option (Grid 12) := box6006_15_gram2_run8Rows.map Grid.ofRows
private theorem box6006_15_gram2_run8_eq : (box6006_15_gram2_run0.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130)) = box6006_15_gram2_run8 := by decide +kernel

private def box6006_15_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram2_run8.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a79493847483))).map Grid.toRows)
private def box6006_15_gram2_run16 : Option (Grid 12) := box6006_15_gram2_run16Rows.map Grid.ofRows
private theorem box6006_15_gram2_run16_eq : (box6006_15_gram2_run8.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a79493847483)) = box6006_15_gram2_run16 := by decide +kernel

private def box6006_15_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram2_run16.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210))).map Grid.toRows)
private def box6006_15_gram2_run24 : Option (Grid 12) := box6006_15_gram2_run24Rows.map Grid.ofRows
private theorem box6006_15_gram2_run24_eq : (box6006_15_gram2_run16.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210)) = box6006_15_gram2_run24 := by decide +kernel

private def box6006_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram2_run24.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384))).map Grid.toRows)
private def box6006_15_gram2_run32 : Option (Grid 12) := box6006_15_gram2_run32Rows.map Grid.ofRows
private theorem box6006_15_gram2_run32_eq : (box6006_15_gram2_run24.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384)) = box6006_15_gram2_run32 := by decide +kernel

private def box6006_15_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram2_run32.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297))).map Grid.toRows)
private def box6006_15_gram2_run40 : Option (Grid 12) := box6006_15_gram2_run40Rows.map Grid.ofRows
private theorem box6006_15_gram2_run40_eq : (box6006_15_gram2_run32.bind (run row6006Orientation.signs 8 0x42b3b48343b2b342b432321042a93297)) = box6006_15_gram2_run40 := by decide +kernel

private theorem box6006_15_gram2_run : box6006_15_gram1_left.bind (run row6006Orientation.signs 48 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130a798b987839632969286a894a3949843) = box6006_15_gram2_run40 :=
  run_from_eq row6006Orientation.signs 8 40 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130a798b987839632969286a894a3949843 box6006_15_gram2_run0_eq (run_from_eq row6006Orientation.signs 8 32 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130 box6006_15_gram2_run8_eq (run_from_eq row6006Orientation.signs 8 24 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a79493847483 box6006_15_gram2_run16_eq (run_from_eq row6006Orientation.signs 8 16 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210 box6006_15_gram2_run24_eq (run_from_eq row6006Orientation.signs 8 8 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384 box6006_15_gram2_run32_eq (box6006_15_gram2_run40_eq)))))

def box6006_15_gram2 : Tree 12 := .close 48 0x42b3b48343b2b342b432321042a93297b48783969286a2b572b5b2a5a2949384b293ba83428398738230423021303210a397839632969286a894a7949384748342834083987380438062603282912130a798b987839632969286a894a3949843
private theorem box6006_15_gram2_checked : box6006_15_gram2.checkToFrom row6006Orientation.signs (fun _ => false) box6006_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box6006_15_gram2_run (by decide +kernel)

private def box6006_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram1_right.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210839632969286829442839873983242302130321083963296928682934283983221303210829121303296928682939873))).map Grid.toRows)
private def box6006_15_gram3_run0 : Option (Grid 12) := box6006_15_gram3_run0Rows.map Grid.ofRows
private theorem box6006_15_gram3_run0_eq : (box6006_15_gram1_right.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210839632969286829442839873983242302130321083963296928682934283983221303210829121303296928682939873)) = box6006_15_gram3_run0 := by decide +kernel

private def box6006_15_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run0.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294428398739832403143214230213032108396329692868294428398739832423021303210839632969286829342839832))).map Grid.toRows)
private def box6006_15_gram3_run8 : Option (Grid 12) := box6006_15_gram3_run8Rows.map Grid.ofRows
private theorem box6006_15_gram3_run8_eq : (box6006_15_gram3_run0.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294428398739832403143214230213032108396329692868294428398739832423021303210839632969286829342839832)) = box6006_15_gram3_run8 := by decide +kernel

private def box6006_15_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run8.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a29482944283987398324031432142302130321083963296928682944283987398324230))).map Grid.toRows)
private def box6006_15_gram3_run16 : Option (Grid 12) := box6006_15_gram3_run16Rows.map Grid.ofRows
private theorem box6006_15_gram3_run16_eq : (box6006_15_gram3_run8.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a29482944283987398324031432142302130321083963296928682944283987398324230)) = box6006_15_gram3_run16 := by decide +kernel

private def box6006_15_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run16.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210))).map Grid.toRows)
private def box6006_15_gram3_run24 : Option (Grid 12) := box6006_15_gram3_run24Rows.map Grid.ofRows
private theorem box6006_15_gram3_run24_eq : (box6006_15_gram3_run16.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210)) = box6006_15_gram3_run24 := by decide +kernel

private def box6006_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run24.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294))).map Grid.toRows)
private def box6006_15_gram3_run32 : Option (Grid 12) := box6006_15_gram3_run32Rows.map Grid.ofRows
private theorem box6006_15_gram3_run32_eq : (box6006_15_gram3_run24.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294)) = box6006_15_gram3_run32 := by decide +kernel

private def box6006_15_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run32.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a294428398739832403143214230))).map Grid.toRows)
private def box6006_15_gram3_run40 : Option (Grid 12) := box6006_15_gram3_run40Rows.map Grid.ofRows
private theorem box6006_15_gram3_run40_eq : (box6006_15_gram3_run32.bind (run row6006Orientation.signs 8 0x40323241403142302130432032103296928642a5a294428398739832403143214230)) = box6006_15_gram3_run40 := by decide +kernel

private def box6006_15_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run40.bind (run row6006Orientation.signs 8 0x403232414031423021304320321032969286))).map Grid.toRows)
private def box6006_15_gram3_run48 : Option (Grid 12) := box6006_15_gram3_run48Rows.map Grid.ofRows
private theorem box6006_15_gram3_run48_eq : (box6006_15_gram3_run40.bind (run row6006Orientation.signs 8 0x403232414031423021304320321032969286)) = box6006_15_gram3_run48 := by decide +kernel

private def box6006_15_gram3_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram3_run48.bind (run row6006Orientation.signs 1 0x4032))).map Grid.toRows)
private def box6006_15_gram3_run56 : Option (Grid 12) := box6006_15_gram3_run56Rows.map Grid.ofRows
private theorem box6006_15_gram3_run56_eq : (box6006_15_gram3_run48.bind (run row6006Orientation.signs 1 0x4032)) = box6006_15_gram3_run56 := by decide +kernel

private theorem box6006_15_gram3_run : box6006_15_gram1_right.bind (run row6006Orientation.signs 57 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210839632969286829442839873983242302130321083963296928682934283983221303210829121303296928682939873) = box6006_15_gram3_run56 :=
  run_from_eq row6006Orientation.signs 8 49 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210839632969286829442839873983242302130321083963296928682934283983221303210829121303296928682939873 box6006_15_gram3_run0_eq (run_from_eq row6006Orientation.signs 8 41 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294428398739832403143214230213032108396329692868294428398739832423021303210839632969286829342839832 box6006_15_gram3_run8_eq (run_from_eq row6006Orientation.signs 8 33 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a29482944283987398324031432142302130321083963296928682944283987398324230 box6006_15_gram3_run16_eq (run_from_eq row6006Orientation.signs 8 25 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210 box6006_15_gram3_run24_eq (run_from_eq row6006Orientation.signs 8 17 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a2948294 box6006_15_gram3_run32_eq (run_from_eq row6006Orientation.signs 8 9 0x40323241403142302130432032103296928642a5a294428398739832403143214230 box6006_15_gram3_run40_eq (run_from_eq row6006Orientation.signs 8 1 0x403232414031423021304320321032969286 box6006_15_gram3_run48_eq (box6006_15_gram3_run56_eq)))))))

def box6006_15_gram3 : Tree 12 := .close 57 0x40323241403142302130432032103296928642a5a2944283987398324031432142302130321083963296928642a5a294829442839873983240314321423021303210839632969286829442839873983242302130321083963296928682934283983221303210829121303296928682939873
private theorem box6006_15_gram3_checked : box6006_15_gram3.checkToFrom row6006Orientation.signs (fun _ => false) box6006_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box6006_15_gram3_run (by decide +kernel)

def box6006_15_gram1 : Tree 12 := .split 19 0x32102130321082913261213032612130321075b4b48332612130b374b4839843326121303210 3 9 (-150315342423430) box6006_15_gram2 box6006_15_gram3
private theorem box6006_15_gram1_checked : box6006_15_gram1.checkToFrom row6006Orientation.signs (fun _ => false) box6006_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box6006_15_gram1_run box6006_15_gram1_left_eq box6006_15_gram1_right_eq box6006_15_gram2_checked box6006_15_gram3_checked

private def box6006_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram0_right.bind (run row6006Orientation.signs 8 0x31203296928682939283987398328291326121303210))).map Grid.toRows)
private def box6006_15_gram4_run0 : Option (Grid 12) := box6006_15_gram4_run0Rows.map Grid.ofRows
private theorem box6006_15_gram4_run0_eq : (box6006_15_gram0_right.bind (run row6006Orientation.signs 8 0x31203296928682939283987398328291326121303210)) = box6006_15_gram4_run0 := by decide +kernel

private def box6006_15_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_15_gram4_run0.bind (run row6006Orientation.signs 3 0x312032969286))).map Grid.toRows)
private def box6006_15_gram4_run8 : Option (Grid 12) := box6006_15_gram4_run8Rows.map Grid.ofRows
private theorem box6006_15_gram4_run8_eq : (box6006_15_gram4_run0.bind (run row6006Orientation.signs 3 0x312032969286)) = box6006_15_gram4_run8 := by decide +kernel

private theorem box6006_15_gram4_run : box6006_15_gram0_right.bind (run row6006Orientation.signs 11 0x31203296928682939283987398328291326121303210) = box6006_15_gram4_run8 :=
  run_from_eq row6006Orientation.signs 8 3 0x31203296928682939283987398328291326121303210 box6006_15_gram4_run0_eq (box6006_15_gram4_run8_eq)

def box6006_15_gram4 : Tree 12 := .close 11 0x31203296928682939283987398328291326121303210
private theorem box6006_15_gram4_checked : box6006_15_gram4.checkToFrom row6006Orientation.signs (fun _ => false) box6006_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box6006_15_gram4_run (by decide +kernel)

def box6006_15_gram0 : Tree 12 := .split 24 0x40312130b3879387438793849874b37474838743814332612130321043878374b4837483874321303210438798438743 3 9 (-123556939096910) box6006_15_gram1 box6006_15_gram4
private theorem box6006_15_gram0_checked : box6006_15_gram0.checkToFrom row6006Orientation.signs (fun _ => false) box6006_15_start = true :=
  Tree.checkToFrom_split_eq box6006_15_gram0_run box6006_15_gram0_left_eq box6006_15_gram0_right_eq box6006_15_gram1_checked box6006_15_gram4_checked

def box6006_15 : CoherenceTree 12 := .box box6006_15_gram0

theorem box6006_15_checked : box6006_15.withAngles row6006Pattern row6006Orientation.signs row6006Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6006Pattern) (s := row6006Orientation.signs) (cuts := row6006Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box6006_15_gram0)
    box6006_15_start_eq box6006_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
