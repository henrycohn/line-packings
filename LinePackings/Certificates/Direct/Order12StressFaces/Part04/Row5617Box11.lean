module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5617_11_start : Option (Grid 12) := box5617_11_startRows.map Grid.ofRows
private theorem box5617_11_start_eq : (some (angleStart row5617Pattern row5617Cuts (208590549928640, 208959985835573))) = box5617_11_start := by decide +kernel

private def box5617_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_start.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a29583748174768374837183874332612130321043878374817476a37483718387434371326121303210))).map Grid.toRows)
private def box5617_11_gram0_run0 : Option (Grid 12) := box5617_11_gram0_run0Rows.map Grid.ofRows
private theorem box5617_11_gram0_run0_eq : (box5617_11_start.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a29583748174768374837183874332612130321043878374817476a37483718387434371326121303210)) = box5617_11_gram0_run0 := by decide +kernel

private def box5617_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run0.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a295837481747683748371838743326121303210438783748174))).map Grid.toRows)
private def box5617_11_gram0_run8 : Option (Grid 12) := box5617_11_gram0_run8Rows.map Grid.ofRows
private theorem box5617_11_gram0_run8_eq : (box5617_11_gram0_run0.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a295837481747683748371838743326121303210438783748174)) = box5617_11_gram0_run8 := by decide +kernel

private def box5617_11_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run8.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a2958374817476837483))).map Grid.toRows)
private def box5617_11_gram0_run16 : Option (Grid 12) := box5617_11_gram0_run16Rows.map Grid.ofRows
private theorem box5617_11_gram0_run16_eq : (box5617_11_gram0_run8.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a2958374817476837483)) = box5617_11_gram0_run16 := by decide +kernel

private def box5617_11_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run16.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261))).map Grid.toRows)
private def box5617_11_gram0_run24 : Option (Grid 12) := box5617_11_gram0_run24Rows.map Grid.ofRows
private theorem box5617_11_gram0_run24_eq : (box5617_11_gram0_run16.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261)) = box5617_11_gram0_run24 := by decide +kernel

private def box5617_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run24.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a2959384987432612130))).map Grid.toRows)
private def box5617_11_gram0_run32 : Option (Grid 12) := box5617_11_gram0_run32Rows.map Grid.ofRows
private theorem box5617_11_gram0_run32_eq : (box5617_11_gram0_run24.bind (run row5617Orientation.signs 8 0x7261762121303210b387438742878271726132612130321072a9a2959384987432612130)) = box5617_11_gram0_run32 := by decide +kernel

private def box5617_11_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run32.bind (run row5617Orientation.signs 8 0x7261762121303210b38743874287827172613261))).map Grid.toRows)
private def box5617_11_gram0_run40 : Option (Grid 12) := box5617_11_gram0_run40Rows.map Grid.ofRows
private theorem box5617_11_gram0_run40_eq : (box5617_11_gram0_run32.bind (run row5617Orientation.signs 8 0x7261762121303210b38743874287827172613261)) = box5617_11_gram0_run40 := by decide +kernel

private def box5617_11_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_run40.bind (run row5617Orientation.signs 2 0x72617621))).map Grid.toRows)
private def box5617_11_gram0_run48 : Option (Grid 12) := box5617_11_gram0_run48Rows.map Grid.ofRows
private theorem box5617_11_gram0_run48_eq : (box5617_11_gram0_run40.bind (run row5617Orientation.signs 2 0x72617621)) = box5617_11_gram0_run48 := by decide +kernel

private theorem box5617_11_gram0_run : box5617_11_start.bind (run row5617Orientation.signs 50 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a29583748174768374837183874332612130321043878374817476a37483718387434371326121303210) = box5617_11_gram0_run48 :=
  run_from_eq row5617Orientation.signs 8 42 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a29583748174768374837183874332612130321043878374817476a37483718387434371326121303210 box5617_11_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 34 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a295837481747683748371838743326121303210438783748174 box5617_11_gram0_run8_eq (run_from_eq row5617Orientation.signs 8 26 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a2958374817476837483 box5617_11_gram0_run16_eq (run_from_eq row5617Orientation.signs 8 18 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261 box5617_11_gram0_run24_eq (run_from_eq row5617Orientation.signs 8 10 0x7261762121303210b387438742878271726132612130321072a9a2959384987432612130 box5617_11_gram0_run32_eq (run_from_eq row5617Orientation.signs 8 2 0x7261762121303210b38743874287827172613261 box5617_11_gram0_run40_eq (box5617_11_gram0_run48_eq))))))

private def box5617_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_11_gram0_run48 0 0 1 9 (100961058149451) false).map Grid.toRows)
private def box5617_11_gram0_left : Option (Grid 12) := box5617_11_gram0_leftRows.map Grid.ofRows
private theorem box5617_11_gram0_left_eq : splitChild? row5617Orientation.signs box5617_11_gram0_run48 0 0 1 9 (100961058149451) false = box5617_11_gram0_left := by decide +kernel

private def box5617_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_11_gram0_run48 0 0 1 9 (100961058149451) true).map Grid.toRows)
private def box5617_11_gram0_right : Option (Grid 12) := box5617_11_gram0_rightRows.map Grid.ofRows
private theorem box5617_11_gram0_right_eq : splitChild? row5617Orientation.signs box5617_11_gram0_run48 0 0 1 9 (100961058149451) true = box5617_11_gram0_right := by decide +kernel

private def box5617_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_left.bind (run row5617Orientation.signs 8 0x7243321042862130648732617621213032103261213032103261213032107183326121303210326121303210))).map Grid.toRows)
private def box5617_11_gram1_run0 : Option (Grid 12) := box5617_11_gram1_run0Rows.map Grid.ofRows
private theorem box5617_11_gram1_run0_eq : (box5617_11_gram0_left.bind (run row5617Orientation.signs 8 0x7243321042862130648732617621213032103261213032103261213032107183326121303210326121303210)) = box5617_11_gram1_run0 := by decide +kernel

private def box5617_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram1_run0.bind (run row5617Orientation.signs 8 0x72433210428621306487326176212130321032612130321032612130))).map Grid.toRows)
private def box5617_11_gram1_run8 : Option (Grid 12) := box5617_11_gram1_run8Rows.map Grid.ofRows
private theorem box5617_11_gram1_run8_eq : (box5617_11_gram1_run0.bind (run row5617Orientation.signs 8 0x72433210428621306487326176212130321032612130321032612130)) = box5617_11_gram1_run8 := by decide +kernel

private def box5617_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram1_run8.bind (run row5617Orientation.signs 6 0x724332104286213064873261))).map Grid.toRows)
private def box5617_11_gram1_run16 : Option (Grid 12) := box5617_11_gram1_run16Rows.map Grid.ofRows
private theorem box5617_11_gram1_run16_eq : (box5617_11_gram1_run8.bind (run row5617Orientation.signs 6 0x724332104286213064873261)) = box5617_11_gram1_run16 := by decide +kernel

private theorem box5617_11_gram1_run : box5617_11_gram0_left.bind (run row5617Orientation.signs 22 0x7243321042862130648732617621213032103261213032103261213032107183326121303210326121303210) = box5617_11_gram1_run16 :=
  run_from_eq row5617Orientation.signs 8 14 0x7243321042862130648732617621213032103261213032103261213032107183326121303210326121303210 box5617_11_gram1_run0_eq (run_from_eq row5617Orientation.signs 8 6 0x72433210428621306487326176212130321032612130321032612130 box5617_11_gram1_run8_eq (box5617_11_gram1_run16_eq))

private def box5617_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_11_gram1_run16 0 0 3 9 (-136116500460895) false).map Grid.toRows)
private def box5617_11_gram1_left : Option (Grid 12) := box5617_11_gram1_leftRows.map Grid.ofRows
private theorem box5617_11_gram1_left_eq : splitChild? row5617Orientation.signs box5617_11_gram1_run16 0 0 3 9 (-136116500460895) false = box5617_11_gram1_left := by decide +kernel

private def box5617_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_11_gram1_run16 0 0 3 9 (-136116500460895) true).map Grid.toRows)
private def box5617_11_gram1_right : Option (Grid 12) := box5617_11_gram1_rightRows.map Grid.ofRows
private theorem box5617_11_gram1_right_eq : splitChild? row5617Orientation.signs box5617_11_gram1_run16 0 0 3 9 (-136116500460895) true = box5617_11_gram1_right := by decide +kernel

private def box5617_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram1_left.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271213072a9a29732978396928672939843))).map Grid.toRows)
private def box5617_11_gram2_run0 : Option (Grid 12) := box5617_11_gram2_run0Rows.map Grid.ofRows
private theorem box5617_11_gram2_run0_eq : (box5617_11_gram1_left.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271213072a9a29732978396928672939843)) = box5617_11_gram2_run0 := by decide +kernel

private def box5617_11_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram2_run0.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271))).map Grid.toRows)
private def box5617_11_gram2_run8 : Option (Grid 12) := box5617_11_gram2_run8Rows.map Grid.ofRows
private theorem box5617_11_gram2_run8_eq : (box5617_11_gram2_run0.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271)) = box5617_11_gram2_run8 := by decide +kernel

private def box5617_11_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram2_run8.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a295))).map Grid.toRows)
private def box5617_11_gram2_run16 : Option (Grid 12) := box5617_11_gram2_run16Rows.map Grid.ofRows
private theorem box5617_11_gram2_run16_eq : (box5617_11_gram2_run8.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a295)) = box5617_11_gram2_run16 := by decide +kernel

private def box5617_11_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram2_run16.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130))).map Grid.toRows)
private def box5617_11_gram2_run24 : Option (Grid 12) := box5617_11_gram2_run24Rows.map Grid.ofRows
private theorem box5617_11_gram2_run24_eq : (box5617_11_gram2_run16.bind (run row5617Orientation.signs 8 0xa2979286a2b5b2a5b2937283ba739873937282712130)) = box5617_11_gram2_run24 := by decide +kernel

private def box5617_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram2_run24.bind (run row5617Orientation.signs 3 0xa2979286a2b5))).map Grid.toRows)
private def box5617_11_gram2_run32 : Option (Grid 12) := box5617_11_gram2_run32Rows.map Grid.ofRows
private theorem box5617_11_gram2_run32_eq : (box5617_11_gram2_run24.bind (run row5617Orientation.signs 3 0xa2979286a2b5)) = box5617_11_gram2_run32 := by decide +kernel

private theorem box5617_11_gram2_run : box5617_11_gram1_left.bind (run row5617Orientation.signs 35 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271213072a9a29732978396928672939843) = box5617_11_gram2_run32 :=
  run_from_eq row5617Orientation.signs 8 27 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271213072a9a29732978396928672939843 box5617_11_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 19 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271 box5617_11_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 11 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a295 box5617_11_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 3 0xa2979286a2b5b2a5b2937283ba739873937282712130 box5617_11_gram2_run24_eq (box5617_11_gram2_run32_eq))))

def box5617_11_gram2 : Tree 12 := .close 35 0xa2979286a2b5b2a5b2937283ba739873937282712130321072a9a397a297329783969286a29593849874748372837183814395a28271213072a9a29732978396928672939843
private theorem box5617_11_gram2_checked : box5617_11_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_11_gram2_run (by decide +kernel)

private def box5617_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram1_right.bind (run row5617Orientation.signs 8 0x32a9a397938732a69286a2b5ba93b2939832))).map Grid.toRows)
private def box5617_11_gram3_run0 : Option (Grid 12) := box5617_11_gram3_run0Rows.map Grid.ofRows
private theorem box5617_11_gram3_run0_eq : (box5617_11_gram1_right.bind (run row5617Orientation.signs 8 0x32a9a397938732a69286a2b5ba93b2939832)) = box5617_11_gram3_run0 := by decide +kernel

private def box5617_11_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram3_run0.bind (run row5617Orientation.signs 1 0x32a9))).map Grid.toRows)
private def box5617_11_gram3_run8 : Option (Grid 12) := box5617_11_gram3_run8Rows.map Grid.ofRows
private theorem box5617_11_gram3_run8_eq : (box5617_11_gram3_run0.bind (run row5617Orientation.signs 1 0x32a9)) = box5617_11_gram3_run8 := by decide +kernel

private theorem box5617_11_gram3_run : box5617_11_gram1_right.bind (run row5617Orientation.signs 9 0x32a9a397938732a69286a2b5ba93b2939832) = box5617_11_gram3_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x32a9a397938732a69286a2b5ba93b2939832 box5617_11_gram3_run0_eq (box5617_11_gram3_run8_eq)

def box5617_11_gram3 : Tree 12 := .close 9 0x32a9a397938732a69286a2b5ba93b2939832
private theorem box5617_11_gram3_checked : box5617_11_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_11_gram3_run (by decide +kernel)

def box5617_11_gram1 : Tree 12 := .split 22 0x7243321042862130648732617621213032103261213032103261213032107183326121303210326121303210 3 9 (-136116500460895) box5617_11_gram2 box5617_11_gram3
private theorem box5617_11_gram1_checked : box5617_11_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_11_gram1_run box5617_11_gram1_left_eq box5617_11_gram1_right_eq box5617_11_gram2_checked box5617_11_gram3_checked

private def box5617_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_11_gram0_right.bind (run row5617Orientation.signs 4 0x3210218681949861))).map Grid.toRows)
private def box5617_11_gram4_run0 : Option (Grid 12) := box5617_11_gram4_run0Rows.map Grid.ofRows
private theorem box5617_11_gram4_run0_eq : (box5617_11_gram0_right.bind (run row5617Orientation.signs 4 0x3210218681949861)) = box5617_11_gram4_run0 := by decide +kernel

private theorem box5617_11_gram4_run : box5617_11_gram0_right.bind (run row5617Orientation.signs 4 0x3210218681949861) = box5617_11_gram4_run0 :=
  box5617_11_gram4_run0_eq

def box5617_11_gram4 : Tree 12 := .close 4 0x3210218681949861
private theorem box5617_11_gram4_checked : box5617_11_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_11_gram4_run (by decide +kernel)

def box5617_11_gram0 : Tree 12 := .split 50 0x7261762121303210b387438742878271726132612130321072a9a295938498743261213032106473726387438143714395a23261213032104387a29583748174768374837183874332612130321043878374817476a37483718387434371326121303210 1 9 (100961058149451) box5617_11_gram1 box5617_11_gram4
private theorem box5617_11_gram0_checked : box5617_11_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_11_start = true :=
  Tree.checkToFrom_split_eq box5617_11_gram0_run box5617_11_gram0_left_eq box5617_11_gram0_right_eq box5617_11_gram1_checked box5617_11_gram4_checked

def box5617_11 : CoherenceTree 12 := .box box5617_11_gram0

theorem box5617_11_checked : box5617_11.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5617_11_gram0)
    box5617_11_start_eq box5617_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
