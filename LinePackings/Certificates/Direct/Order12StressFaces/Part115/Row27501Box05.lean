module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27501_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27501_5_start : Option (Grid 12) := box27501_5_startRows.map Grid.ofRows
private theorem box27501_5_start_eq : (some (angleStart row27501Pattern row27501Cuts (205635062673177, 206004498580110))) = box27501_5_start := by decide +kernel

private def box27501_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_start.bind (run row27501Orientation.signs 32 0x63946094506196504350609450619650609450616521602196503210216560946521602150219650b16521655061652160215021216560946521965021656521502154baa6b5a2b573959275b2652165a48160518641652150212150))).map Grid.toRows)
private def box27501_5_gram0_run0 : Option (Grid 12) := box27501_5_gram0_run0Rows.map Grid.ofRows
private theorem box27501_5_gram0_run0_eq : (box27501_5_start.bind (run row27501Orientation.signs 32 0x63946094506196504350609450619650609450616521602196503210216560946521602150219650b16521655061652160215021216560946521965021656521502154baa6b5a2b573959275b2652165a48160518641652150212150)) = box27501_5_gram0_run0 := by decide +kernel

private def box27501_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram0_run0.bind (run row27501Orientation.signs 14 0x63946094506196504350609450619650609450616521602196503210))).map Grid.toRows)
private def box27501_5_gram0_run32 : Option (Grid 12) := box27501_5_gram0_run32Rows.map Grid.ofRows
private theorem box27501_5_gram0_run32_eq : (box27501_5_gram0_run0.bind (run row27501Orientation.signs 14 0x63946094506196504350609450619650609450616521602196503210)) = box27501_5_gram0_run32 := by decide +kernel

private theorem box27501_5_gram0_run : box27501_5_start.bind (run row27501Orientation.signs 46 0x63946094506196504350609450619650609450616521602196503210216560946521602150219650b16521655061652160215021216560946521965021656521502154baa6b5a2b573959275b2652165a48160518641652150212150) = box27501_5_gram0_run32 :=
  run_from_eq row27501Orientation.signs 32 14 0x63946094506196504350609450619650609450616521602196503210216560946521602150219650b16521655061652160215021216560946521965021656521502154baa6b5a2b573959275b2652165a48160518641652150212150 box27501_5_gram0_run0_eq (box27501_5_gram0_run32_eq)

private def box27501_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram0_run32 0 0 0 7 (85719183548105) false).map Grid.toRows)
private def box27501_5_gram0_left : Option (Grid 12) := box27501_5_gram0_leftRows.map Grid.ofRows
private theorem box27501_5_gram0_left_eq : splitChild? row27501Orientation.signs box27501_5_gram0_run32 0 0 0 7 (85719183548105) false = box27501_5_gram0_left := by decide +kernel

private def box27501_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram0_run32 0 0 0 7 (85719183548105) true).map Grid.toRows)
private def box27501_5_gram0_right : Option (Grid 12) := box27501_5_gram0_rightRows.map Grid.ofRows
private theorem box27501_5_gram0_right_eq : splitChild? row27501Orientation.signs box27501_5_gram0_run32 0 0 0 7 (85719183548105) true = box27501_5_gram0_right := by decide +kernel

private def box27501_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram0_left.bind (run row27501Orientation.signs 12 0xb15282b1b287b15282b1b287b15282b1b287b15282b17130))).map Grid.toRows)
private def box27501_5_gram1_run0 : Option (Grid 12) := box27501_5_gram1_run0Rows.map Grid.ofRows
private theorem box27501_5_gram1_run0_eq : (box27501_5_gram0_left.bind (run row27501Orientation.signs 12 0xb15282b1b287b15282b1b287b15282b1b287b15282b17130)) = box27501_5_gram1_run0 := by decide +kernel

private theorem box27501_5_gram1_run : box27501_5_gram0_left.bind (run row27501Orientation.signs 12 0xb15282b1b287b15282b1b287b15282b1b287b15282b17130) = box27501_5_gram1_run0 :=
  box27501_5_gram1_run0_eq

private def box27501_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram1_run0 0 0 1 7 (-126924966583759) false).map Grid.toRows)
private def box27501_5_gram1_left : Option (Grid 12) := box27501_5_gram1_leftRows.map Grid.ofRows
private theorem box27501_5_gram1_left_eq : splitChild? row27501Orientation.signs box27501_5_gram1_run0 0 0 1 7 (-126924966583759) false = box27501_5_gram1_left := by decide +kernel

private def box27501_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram1_run0 0 0 1 7 (-126924966583759) true).map Grid.toRows)
private def box27501_5_gram1_right : Option (Grid 12) := box27501_5_gram1_rightRows.map Grid.ofRows
private theorem box27501_5_gram1_right_eq : splitChild? row27501Orientation.signs box27501_5_gram1_run0 0 0 1 7 (-126924966583759) true = box27501_5_gram1_right := by decide +kernel

private def box27501_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram1_left.bind (run row27501Orientation.signs 32 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a6212130321065baa6b5639563949653a681a281a26186216521632143502130b3103210b06286a150212130b287a287a175617486726372a7815471827132717621))).map Grid.toRows)
private def box27501_5_gram2_run0 : Option (Grid 12) := box27501_5_gram2_run0Rows.map Grid.ofRows
private theorem box27501_5_gram2_run0_eq : (box27501_5_gram1_left.bind (run row27501Orientation.signs 32 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a6212130321065baa6b5639563949653a681a281a26186216521632143502130b3103210b06286a150212130b287a287a175617486726372a7815471827132717621)) = box27501_5_gram2_run0 := by decide +kernel

private def box27501_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram2_run0.bind (run row27501Orientation.signs 32 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a621))).map Grid.toRows)
private def box27501_5_gram2_run32 : Option (Grid 12) := box27501_5_gram2_run32Rows.map Grid.ofRows
private theorem box27501_5_gram2_run32_eq : (box27501_5_gram2_run0.bind (run row27501Orientation.signs 32 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a621)) = box27501_5_gram2_run32 := by decide +kernel

private def box27501_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram2_run32.bind (run row27501Orientation.signs 17 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b1749764))).map Grid.toRows)
private def box27501_5_gram2_run64 : Option (Grid 12) := box27501_5_gram2_run64Rows.map Grid.ofRows
private theorem box27501_5_gram2_run64_eq : (box27501_5_gram2_run32.bind (run row27501Orientation.signs 17 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b1749764)) = box27501_5_gram2_run64 := by decide +kernel

private theorem box27501_5_gram2_run : box27501_5_gram1_left.bind (run row27501Orientation.signs 81 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a6212130321065baa6b5639563949653a681a281a26186216521632143502130b3103210b06286a150212130b287a287a175617486726372a7815471827132717621) = box27501_5_gram2_run64 :=
  run_from_eq row27501Orientation.signs 32 49 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a6212130321065baa6b5639563949653a681a281a26186216521632143502130b3103210b06286a150212130b287a287a175617486726372a7815471827132717621 box27501_5_gram2_run0_eq (run_from_eq row27501Orientation.signs 32 17 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a621 box27501_5_gram2_run32_eq (box27501_5_gram2_run64_eq))

def box27501_5_gram2 : Tree 12 := .close 81 0xa162a1526132a281a26182613261213032105297a6b5a1b563959265b165b174976465938163965392538672716276323261632153212130321065ba73b8b486639586a13261a6218621b32153212130321065bab186a6b56395965376533261a6212130321065baa6b5639563949653a681a281a26186216521632143502130b3103210b06286a150212130b287a287a175617486726372a7815471827132717621
private theorem box27501_5_gram2_checked : box27501_5_gram2.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27501_5_gram2_run (by decide +kernel)

private def box27501_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram1_right.bind (run row27501Orientation.signs 32 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1a781a1b5b7a5b175a7b1a781a1b5b7a5b175a74171b8a1b5b7a5b175a7b1a781b287a1b5b7a5b175a7b1a74171b8a287a1b5b7a5b17591759174a7b17651a741))).map Grid.toRows)
private def box27501_5_gram3_run0 : Option (Grid 12) := box27501_5_gram3_run0Rows.map Grid.ofRows
private theorem box27501_5_gram3_run0_eq : (box27501_5_gram1_right.bind (run row27501Orientation.signs 32 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1a781a1b5b7a5b175a7b1a781a1b5b7a5b175a74171b8a1b5b7a5b175a7b1a781b287a1b5b7a5b175a7b1a74171b8a287a1b5b7a5b17591759174a7b17651a741)) = box27501_5_gram3_run0 := by decide +kernel

private def box27501_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram3_run0.bind (run row27501Orientation.signs 32 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1))).map Grid.toRows)
private def box27501_5_gram3_run32 : Option (Grid 12) := box27501_5_gram3_run32Rows.map Grid.ofRows
private theorem box27501_5_gram3_run32_eq : (box27501_5_gram3_run0.bind (run row27501Orientation.signs 32 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1)) = box27501_5_gram3_run32 := by decide +kernel

private def box27501_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram3_run32.bind (run row27501Orientation.signs 15 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5))).map Grid.toRows)
private def box27501_5_gram3_run64 : Option (Grid 12) := box27501_5_gram3_run64Rows.map Grid.ofRows
private theorem box27501_5_gram3_run64_eq : (box27501_5_gram3_run32.bind (run row27501Orientation.signs 15 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5)) = box27501_5_gram3_run64 := by decide +kernel

private theorem box27501_5_gram3_run : box27501_5_gram1_right.bind (run row27501Orientation.signs 79 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1a781a1b5b7a5b175a7b1a781a1b5b7a5b175a74171b8a1b5b7a5b175a7b1a781b287a1b5b7a5b175a7b1a74171b8a287a1b5b7a5b17591759174a7b17651a741) = box27501_5_gram3_run64 :=
  run_from_eq row27501Orientation.signs 32 47 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1a781a1b5b7a5b175a7b1a781a1b5b7a5b175a74171b8a1b5b7a5b175a7b1a781b287a1b5b7a5b175a7b1a74171b8a287a1b5b7a5b17591759174a7b17651a741 box27501_5_gram3_run0_eq (run_from_eq row27501Orientation.signs 32 15 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1 box27501_5_gram3_run32_eq (box27501_5_gram3_run64_eq))

private def box27501_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram3_run64 0 0 0 7 (52351368892895) false).map Grid.toRows)
private def box27501_5_gram3_left : Option (Grid 12) := box27501_5_gram3_leftRows.map Grid.ofRows
private theorem box27501_5_gram3_left_eq : splitChild? row27501Orientation.signs box27501_5_gram3_run64 0 0 0 7 (52351368892895) false = box27501_5_gram3_left := by decide +kernel

private def box27501_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_5_gram3_run64 0 0 0 7 (52351368892895) true).map Grid.toRows)
private def box27501_5_gram3_right : Option (Grid 12) := box27501_5_gram3_rightRows.map Grid.ofRows
private theorem box27501_5_gram3_right_eq : splitChild? row27501Orientation.signs box27501_5_gram3_run64 0 0 0 7 (52351368892895) true = box27501_5_gram3_right := by decide +kernel

private def box27501_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram3_left.bind (run row27501Orientation.signs 32 0x956295329261963192316321917097407130213053105210321065baa6b56394619461749073a681967143715071407170518621762165215021917097407130213073b84395b37561945073867286a196715471b37032709170764071307310))).map Grid.toRows)
private def box27501_5_gram4_run0 : Option (Grid 12) := box27501_5_gram4_run0Rows.map Grid.ofRows
private theorem box27501_5_gram4_run0_eq : (box27501_5_gram3_left.bind (run row27501Orientation.signs 32 0x956295329261963192316321917097407130213053105210321065baa6b56394619461749073a681967143715071407170518621762165215021917097407130213073b84395b37561945073867286a196715471b37032709170764071307310)) = box27501_5_gram4_run0 := by decide +kernel

private def box27501_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram4_run0.bind (run row27501Orientation.signs 16 0x956295329261963192316321917097407130213053105210321065baa6b56394))).map Grid.toRows)
private def box27501_5_gram4_run32 : Option (Grid 12) := box27501_5_gram4_run32Rows.map Grid.ofRows
private theorem box27501_5_gram4_run32_eq : (box27501_5_gram4_run0.bind (run row27501Orientation.signs 16 0x956295329261963192316321917097407130213053105210321065baa6b56394)) = box27501_5_gram4_run32 := by decide +kernel

private theorem box27501_5_gram4_run : box27501_5_gram3_left.bind (run row27501Orientation.signs 48 0x956295329261963192316321917097407130213053105210321065baa6b56394619461749073a681967143715071407170518621762165215021917097407130213073b84395b37561945073867286a196715471b37032709170764071307310) = box27501_5_gram4_run32 :=
  run_from_eq row27501Orientation.signs 32 16 0x956295329261963192316321917097407130213053105210321065baa6b56394619461749073a681967143715071407170518621762165215021917097407130213073b84395b37561945073867286a196715471b37032709170764071307310 box27501_5_gram4_run0_eq (box27501_5_gram4_run32_eq)

def box27501_5_gram4 : Tree 12 := .close 48 0x956295329261963192316321917097407130213053105210321065baa6b56394619461749073a681967143715071407170518621762165215021917097407130213073b84395b37561945073867286a196715471b37032709170764071307310
private theorem box27501_5_gram4_checked : box27501_5_gram4.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27501_5_gram4_run (by decide +kernel)

private def box27501_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram3_right.bind (run row27501Orientation.signs 32 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5b375b175b1656174976486726072b062a681b971652196706370764021307620b287b7a56094867263726072a7b186a182a1a781a28196713270764071307620))).map Grid.toRows)
private def box27501_5_gram5_run0 : Option (Grid 12) := box27501_5_gram5_run0Rows.map Grid.ofRows
private theorem box27501_5_gram5_run0_eq : (box27501_5_gram3_right.bind (run row27501Orientation.signs 32 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5b375b175b1656174976486726072b062a681b971652196706370764021307620b287b7a56094867263726072a7b186a182a1a781a28196713270764071307620)) = box27501_5_gram5_run0 := by decide +kernel

private def box27501_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram5_run0.bind (run row27501Orientation.signs 32 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5))).map Grid.toRows)
private def box27501_5_gram5_run32 : Option (Grid 12) := box27501_5_gram5_run32Rows.map Grid.ofRows
private theorem box27501_5_gram5_run32_eq : (box27501_5_gram5_run0.bind (run row27501Orientation.signs 32 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5)) = box27501_5_gram5_run32 := by decide +kernel

private def box27501_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram5_run32.bind (run row27501Orientation.signs 10 0x1093907291629652913232619270213097203210))).map Grid.toRows)
private def box27501_5_gram5_run64 : Option (Grid 12) := box27501_5_gram5_run64Rows.map Grid.ofRows
private theorem box27501_5_gram5_run64_eq : (box27501_5_gram5_run32.bind (run row27501Orientation.signs 10 0x1093907291629652913232619270213097203210)) = box27501_5_gram5_run64 := by decide +kernel

private theorem box27501_5_gram5_run : box27501_5_gram3_right.bind (run row27501Orientation.signs 74 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5b375b175b1656174976486726072b062a681b971652196706370764021307620b287b7a56094867263726072a7b186a182a1a781a28196713270764071307620) = box27501_5_gram5_run64 :=
  run_from_eq row27501Orientation.signs 32 42 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5b375b175b1656174976486726072b062a681b971652196706370764021307620b287b7a56094867263726072a7b186a182a1a781a28196713270764071307620 box27501_5_gram5_run0_eq (run_from_eq row27501Orientation.signs 32 10 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5 box27501_5_gram5_run32_eq (box27501_5_gram5_run64_eq))

def box27501_5_gram5 : Tree 12 := .close 74 0x109390729162965291323261927021309720321065ba52973297a6b563959265619461749764907396529270213065ba73b832979176a6b5926597649073a681967032707620b31065ba73b892b652b6a6b5a1b5b375b175b1656174976486726072b062a681b971652196706370764021307620b287b7a56094867263726072a7b186a182a1a781a28196713270764071307620
private theorem box27501_5_gram5_checked : box27501_5_gram5.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27501_5_gram5_run (by decide +kernel)

def box27501_5_gram3 : Tree 12 := .split 79 0x73b8a1b5b17582a1b310a1b5b7a5b175b062a7b1a2b1a781b287a1b5b7a5b17560949253a7b182a1a7819671a1b5b7a5b175a7b1a2b1a78171b8b287a1b5b7a5b175a7b182a1a781a1b5b7a5b175a7b1a2b1a781a1b5b7a5b175b265a7b1a781a1b5b7a5b175a7b1a781a1b5b7a5b175a74171b8a1b5b7a5b175a7b1a781b287a1b5b7a5b175a7b1a74171b8a287a1b5b7a5b17591759174a7b17651a741 0 7 (52351368892895) box27501_5_gram4 box27501_5_gram5
private theorem box27501_5_gram3_checked : box27501_5_gram3.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27501_5_gram3_run box27501_5_gram3_left_eq box27501_5_gram3_right_eq box27501_5_gram4_checked box27501_5_gram5_checked

def box27501_5_gram1 : Tree 12 := .split 12 0xb15282b1b287b15282b1b287b15282b1b287b15282b17130 1 7 (-126924966583759) box27501_5_gram2 box27501_5_gram3
private theorem box27501_5_gram1_checked : box27501_5_gram1.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27501_5_gram1_run box27501_5_gram1_left_eq box27501_5_gram1_right_eq box27501_5_gram2_checked box27501_5_gram3_checked

private def box27501_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_5_gram0_right.bind (run row27501Orientation.signs 10 0x9130917591749064965363726072965076407130))).map Grid.toRows)
private def box27501_5_gram6_run0 : Option (Grid 12) := box27501_5_gram6_run0Rows.map Grid.ofRows
private theorem box27501_5_gram6_run0_eq : (box27501_5_gram0_right.bind (run row27501Orientation.signs 10 0x9130917591749064965363726072965076407130)) = box27501_5_gram6_run0 := by decide +kernel

private theorem box27501_5_gram6_run : box27501_5_gram0_right.bind (run row27501Orientation.signs 10 0x9130917591749064965363726072965076407130) = box27501_5_gram6_run0 :=
  box27501_5_gram6_run0_eq

def box27501_5_gram6 : Tree 12 := .close 10 0x9130917591749064965363726072965076407130
private theorem box27501_5_gram6_checked : box27501_5_gram6.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box27501_5_gram6_run (by decide +kernel)

def box27501_5_gram0 : Tree 12 := .split 46 0x63946094506196504350609450619650609450616521602196503210216560946521602150219650b16521655061652160215021216560946521965021656521502154baa6b5a2b573959275b2652165a48160518641652150212150 0 7 (85719183548105) box27501_5_gram1 box27501_5_gram6
private theorem box27501_5_gram0_checked : box27501_5_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_5_start = true :=
  Tree.checkToFrom_split_eq box27501_5_gram0_run box27501_5_gram0_left_eq box27501_5_gram0_right_eq box27501_5_gram1_checked box27501_5_gram6_checked

def box27501_5 : CoherenceTree 12 := .box box27501_5_gram0

theorem box27501_5_checked : box27501_5.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27501_5_gram0)
    box27501_5_start_eq box27501_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
