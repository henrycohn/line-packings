module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram114_right.bind (run (encodedSigns sides) 13 0x63818061a731863165316310a985a86381636021213073106310))).map Grid.toRows)
private def box251_gram134_run0 : Option (Grid 12) := box251_gram134_run0Rows.map Grid.ofRows
private theorem box251_gram134_run0_eq : (box251_gram114_right.bind (run (encodedSigns sides) 13 0x63818061a731863165316310a985a86381636021213073106310)) = box251_gram134_run0 := by decide +kernel

private theorem box251_gram134_run : box251_gram114_right.bind (run (encodedSigns sides) 13 0x63818061a731863165316310a985a86381636021213073106310) = box251_gram134_run0 :=
  box251_gram134_run0_eq

private def box251_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram134_run0 0 0 3 5 (-82542061198670) false).map Grid.toRows)
private def box251_gram134_left : Option (Grid 12) := box251_gram134_leftRows.map Grid.ofRows
private theorem box251_gram134_left_eq : splitChild? (encodedSigns sides) box251_gram134_run0 0 0 3 5 (-82542061198670) false = box251_gram134_left := by decide +kernel

private def box251_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram134_run0 0 0 3 5 (-82542061198670) true).map Grid.toRows)
private def box251_gram134_right : Option (Grid 12) := box251_gram134_rightRows.map Grid.ofRows
private theorem box251_gram134_right_eq : splitChild? (encodedSigns sides) box251_gram134_run0 0 0 3 5 (-82542061198670) true = box251_gram134_right := by decide +kernel

private def box251_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram134_left.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281321021639853a1533281))).map Grid.toRows)
private def box251_gram135_run0 : Option (Grid 12) := box251_gram135_run0Rows.map Grid.ofRows
private theorem box251_gram135_run0_eq : (box251_gram134_left.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281321021639853a1533281)) = box251_gram135_run0 := by decide +kernel

private theorem box251_gram135_run : box251_gram134_left.bind (run (encodedSigns sides) 14 0x328121633281321021633281321021633281321021639853a1533281) = box251_gram135_run0 :=
  box251_gram135_run0_eq

private def box251_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram135_run0 0 0 1 3 (102854381656990) false).map Grid.toRows)
private def box251_gram135_left : Option (Grid 12) := box251_gram135_leftRows.map Grid.ofRows
private theorem box251_gram135_left_eq : splitChild? (encodedSigns sides) box251_gram135_run0 0 0 1 3 (102854381656990) false = box251_gram135_left := by decide +kernel

private def box251_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram135_run0 0 0 1 3 (102854381656990) true).map Grid.toRows)
private def box251_gram135_right : Option (Grid 12) := box251_gram135_rightRows.map Grid.ofRows
private theorem box251_gram135_right_eq : splitChild? (encodedSigns sides) box251_gram135_run0 0 0 1 3 (102854381656990) true = box251_gram135_right := by decide +kernel

private def box251_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram135_left.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a75094507540731073a471a450618031603140317590a750754065a843a69083a8638163216363815061a541a0318031403165a8a186816343518631653160316310))).map Grid.toRows)
private def box251_gram136_run0 : Option (Grid 12) := box251_gram136_run0Rows.map Grid.ofRows
private theorem box251_gram136_run0_eq : (box251_gram135_left.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a75094507540731073a471a450618031603140317590a750754065a843a69083a8638163216363815061a541a0318031403165a8a186816343518631653160316310)) = box251_gram136_run0 := by decide +kernel

private def box251_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram136_run0.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a750))).map Grid.toRows)
private def box251_gram136_run32 : Option (Grid 12) := box251_gram136_run32Rows.map Grid.ofRows
private theorem box251_gram136_run32_eq : (box251_gram136_run0.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a750)) = box251_gram136_run32 := by decide +kernel

private def box251_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram136_run32.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a73176317590975094507540731032104097715421637062328176317590975094507540731032104097715421637062328176319750945075407310321040977154))).map Grid.toRows)
private def box251_gram136_run64 : Option (Grid 12) := box251_gram136_run64Rows.map Grid.ofRows
private theorem box251_gram136_run64_eq : (box251_gram136_run32.bind (run (encodedSigns sides) 32 0x4097a5747154216370623281a73176317590975094507540731032104097715421637062328176317590975094507540731032104097715421637062328176319750945075407310321040977154)) = box251_gram136_run64 := by decide +kernel

private def box251_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram136_run64.bind (run (encodedSigns sides) 7 0x4097a5747154216370623281a731))).map Grid.toRows)
private def box251_gram136_run96 : Option (Grid 12) := box251_gram136_run96Rows.map Grid.ofRows
private theorem box251_gram136_run96_eq : (box251_gram136_run64.bind (run (encodedSigns sides) 7 0x4097a5747154216370623281a731)) = box251_gram136_run96 := by decide +kernel

private theorem box251_gram136_run : box251_gram135_left.bind (run (encodedSigns sides) 103 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a75094507540731073a471a450618031603140317590a750754065a843a69083a8638163216363815061a541a0318031403165a8a186816343518631653160316310) = box251_gram136_run96 :=
  run_from_eq (encodedSigns sides) 32 71 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a75094507540731073a471a450618031603140317590a750754065a843a69083a8638163216363815061a541a0318031403165a8a186816343518631653160316310 box251_gram136_run0_eq (run_from_eq (encodedSigns sides) 32 39 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a750 box251_gram136_run32_eq (run_from_eq (encodedSigns sides) 32 7 0x4097a5747154216370623281a73176317590975094507540731032104097715421637062328176317590975094507540731032104097715421637062328176319750945075407310321040977154 box251_gram136_run64_eq (box251_gram136_run96_eq)))

private def box251_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram136_run96 0 0 3 5 (-91259296205418) false).map Grid.toRows)
private def box251_gram136_left : Option (Grid 12) := box251_gram136_leftRows.map Grid.ofRows
private theorem box251_gram136_left_eq : splitChild? (encodedSigns sides) box251_gram136_run96 0 0 3 5 (-91259296205418) false = box251_gram136_left := by decide +kernel

private def box251_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram136_run96 0 0 3 5 (-91259296205418) true).map Grid.toRows)
private def box251_gram136_right : Option (Grid 12) := box251_gram136_rightRows.map Grid.ofRows
private theorem box251_gram136_right_eq : splitChild? (encodedSigns sides) box251_gram136_run96 0 0 3 5 (-91259296205418) true = box251_gram136_right := by decide +kernel

private def box251_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram136_left.bind (run (encodedSigns sides) 32 0x90839853805380929042927153415041423140312130431032104297219740979785948571a4a7938793928390838463a9539853a1539153805370623281506176516451435165318721754021303210))).map Grid.toRows)
private def box251_gram137_run0 : Option (Grid 12) := box251_gram137_run0Rows.map Grid.ofRows
private theorem box251_gram137_run0_eq : (box251_gram136_left.bind (run (encodedSigns sides) 32 0x90839853805380929042927153415041423140312130431032104297219740979785948571a4a7938793928390838463a9539853a1539153805370623281506176516451435165318721754021303210)) = box251_gram137_run0 := by decide +kernel

private def box251_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram137_run0.bind (run (encodedSigns sides) 8 0x90839853805380929042927153415041))).map Grid.toRows)
private def box251_gram137_run32 : Option (Grid 12) := box251_gram137_run32Rows.map Grid.ofRows
private theorem box251_gram137_run32_eq : (box251_gram137_run0.bind (run (encodedSigns sides) 8 0x90839853805380929042927153415041)) = box251_gram137_run32 := by decide +kernel

private theorem box251_gram137_run : box251_gram136_left.bind (run (encodedSigns sides) 40 0x90839853805380929042927153415041423140312130431032104297219740979785948571a4a7938793928390838463a9539853a1539153805370623281506176516451435165318721754021303210) = box251_gram137_run32 :=
  run_from_eq (encodedSigns sides) 32 8 0x90839853805380929042927153415041423140312130431032104297219740979785948571a4a7938793928390838463a9539853a1539153805370623281506176516451435165318721754021303210 box251_gram137_run0_eq (box251_gram137_run32_eq)

def box251_gram137 : Tree 12 := .close 40 0x90839853805380929042927153415041423140312130431032104297219740979785948571a4a7938793928390838463a9539853a1539153805370623281506176516451435165318721754021303210
private theorem box251_gram137_checked : box251_gram137.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram136_left = true :=
  Tree.checkToFrom_close_eq box251_gram137_run (by decide +kernel)

private def box251_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram136_right.bind (run (encodedSigns sides) 30 0xba9797a3a7937310a9b77154a793a953706276317590975075407310409773a59485a5747154a7939083a95398538053706276317590975075407310))).map Grid.toRows)
private def box251_gram138_run0 : Option (Grid 12) := box251_gram138_run0Rows.map Grid.ofRows
private theorem box251_gram138_run0_eq : (box251_gram136_right.bind (run (encodedSigns sides) 30 0xba9797a3a7937310a9b77154a793a953706276317590975075407310409773a59485a5747154a7939083a95398538053706276317590975075407310)) = box251_gram138_run0 := by decide +kernel

private theorem box251_gram138_run : box251_gram136_right.bind (run (encodedSigns sides) 30 0xba9797a3a7937310a9b77154a793a953706276317590975075407310409773a59485a5747154a7939083a95398538053706276317590975075407310) = box251_gram138_run0 :=
  box251_gram138_run0_eq

def box251_gram138 : Tree 12 := .close 30 0xba9797a3a7937310a9b77154a793a953706276317590975075407310409773a59485a5747154a7939083a95398538053706276317590975075407310
private theorem box251_gram138_checked : box251_gram138.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram136_right = true :=
  Tree.checkToFrom_close_eq box251_gram138_run (by decide +kernel)

def box251_gram136 : Tree 12 := .split 103 0x4097a5747154216370623281a731763175909750945075407310321040977154216370623281763175909750945075407310321040977154216370623281763197509450754073103210409771547590975094507540409721637062763197509450754073104097706276317310321071a47062a7317631731071a490838463216370626381328164517631a75094507540731073a471a450618031603140317590a750754065a843a69083a8638163216363815061a541a0318031403165a8a186816343518631653160316310 3 5 (-91259296205418) box251_gram137 box251_gram138
private theorem box251_gram136_checked : box251_gram136.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram135_left = true :=
  Tree.checkToFrom_split_eq box251_gram136_run box251_gram136_left_eq box251_gram136_right_eq box251_gram137_checked box251_gram138_checked

private def box251_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram135_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box251_gram139_run0 : Option (Grid 12) := box251_gram139_run0Rows.map Grid.ofRows
private theorem box251_gram139_run0_eq : (box251_gram135_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box251_gram139_run0 := by decide +kernel

private theorem box251_gram139_run : box251_gram135_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box251_gram139_run0 :=
  box251_gram139_run0_eq

def box251_gram139 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box251_gram139_checked : box251_gram139.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram135_right = true :=
  Tree.checkToFrom_close_eq box251_gram139_run (by decide +kernel)

def box251_gram135 : Tree 12 := .split 14 0x328121633281321021633281321021633281321021639853a1533281 1 3 (102854381656990) box251_gram136 box251_gram139
private theorem box251_gram135_checked : box251_gram135.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram134_left = true :=
  Tree.checkToFrom_split_eq box251_gram135_run box251_gram135_left_eq box251_gram135_right_eq box251_gram136_checked box251_gram139_checked

private def box251_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram134_right.bind (run (encodedSigns sides) 15 0x3281216332813210216332813210216332813210216343a6328164516583))).map Grid.toRows)
private def box251_gram140_run0 : Option (Grid 12) := box251_gram140_run0Rows.map Grid.ofRows
private theorem box251_gram140_run0_eq : (box251_gram134_right.bind (run (encodedSigns sides) 15 0x3281216332813210216332813210216332813210216343a6328164516583)) = box251_gram140_run0 := by decide +kernel

private theorem box251_gram140_run : box251_gram134_right.bind (run (encodedSigns sides) 15 0x3281216332813210216332813210216332813210216343a6328164516583) = box251_gram140_run0 :=
  box251_gram140_run0_eq

private def box251_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram140_run0 0 0 1 3 (102854381656990) false).map Grid.toRows)
private def box251_gram140_left : Option (Grid 12) := box251_gram140_leftRows.map Grid.ofRows
private theorem box251_gram140_left_eq : splitChild? (encodedSigns sides) box251_gram140_run0 0 0 1 3 (102854381656990) false = box251_gram140_left := by decide +kernel

private def box251_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram140_run0 0 0 1 3 (102854381656990) true).map Grid.toRows)
private def box251_gram140_right : Option (Grid 12) := box251_gram140_rightRows.map Grid.ofRows
private theorem box251_gram140_right_eq : splitChild? (encodedSigns sides) box251_gram140_run0 0 0 1 3 (102854381656990) true = box251_gram140_right := by decide +kernel

private def box251_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram140_left.bind (run (encodedSigns sides) 32 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a673a4a16381637643a143a0437062763164314031731043a673a4a564658370626381a73176316431a03143a6a18673a4a1638163435165316431603150316310))).map Grid.toRows)
private def box251_gram141_run0 : Option (Grid 12) := box251_gram141_run0Rows.map Grid.ofRows
private theorem box251_gram141_run0_eq : (box251_gram140_left.bind (run (encodedSigns sides) 32 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a673a4a16381637643a143a0437062763164314031731043a673a4a564658370626381a73176316431a03143a6a18673a4a1638163435165316431603150316310)) = box251_gram141_run0 := by decide +kernel

private def box251_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram141_run0.bind (run (encodedSigns sides) 32 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a6))).map Grid.toRows)
private def box251_gram141_run32 : Option (Grid 12) := box251_gram141_run32Rows.map Grid.ofRows
private theorem box251_gram141_run32_eq : (box251_gram141_run0.bind (run (encodedSigns sides) 32 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a6)) = box251_gram141_run32 := by decide +kernel

private def box251_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram141_run32.bind (run (encodedSigns sides) 24 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a0747154764370627631))).map Grid.toRows)
private def box251_gram141_run64 : Option (Grid 12) := box251_gram141_run64Rows.map Grid.ofRows
private theorem box251_gram141_run64_eq : (box251_gram141_run32.bind (run (encodedSigns sides) 24 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a0747154764370627631)) = box251_gram141_run64 := by decide +kernel

private theorem box251_gram141_run : box251_gram140_left.bind (run (encodedSigns sides) 88 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a673a4a16381637643a143a0437062763164314031731043a673a4a564658370626381a73176316431a03143a6a18673a4a1638163435165316431603150316310) = box251_gram141_run64 :=
  run_from_eq (encodedSigns sides) 32 56 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a673a4a16381637643a143a0437062763164314031731043a673a4a564658370626381a73176316431a03143a6a18673a4a1638163435165316431603150316310 box251_gram141_run0_eq (run_from_eq (encodedSigns sides) 32 24 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a6 box251_gram141_run32_eq (box251_gram141_run64_eq))

def box251_gram141 : Tree 12 := .close 88 0x10a3a173a073a1437062437176317130731073a471a4a1737062a7317631a1307130731043a6a074715476437062763175907540713073107154764370627631403175907540731073a471a47643a1437062a73176316431731043a673a471a490837062763164318031a750754043a673a4a16381637643a143a0437062763164314031731043a673a4a564658370626381a73176316431a03143a6a18673a4a1638163435165316431603150316310
private theorem box251_gram141_checked : box251_gram141.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram140_left = true :=
  Tree.checkToFrom_close_eq box251_gram141_run (by decide +kernel)

private def box251_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram140_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box251_gram142_run0 : Option (Grid 12) := box251_gram142_run0Rows.map Grid.ofRows
private theorem box251_gram142_run0_eq : (box251_gram140_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box251_gram142_run0 := by decide +kernel

private theorem box251_gram142_run : box251_gram140_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box251_gram142_run0 :=
  box251_gram142_run0_eq

def box251_gram142 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box251_gram142_checked : box251_gram142.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram140_right = true :=
  Tree.checkToFrom_close_eq box251_gram142_run (by decide +kernel)

def box251_gram140 : Tree 12 := .split 15 0x3281216332813210216332813210216332813210216343a6328164516583 1 3 (102854381656990) box251_gram141 box251_gram142
private theorem box251_gram140_checked : box251_gram140.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram134_right = true :=
  Tree.checkToFrom_split_eq box251_gram140_run box251_gram140_left_eq box251_gram140_right_eq box251_gram141_checked box251_gram142_checked

def box251_gram134 : Tree 12 := .split 13 0x63818061a731863165316310a985a86381636021213073106310 3 5 (-82542061198670) box251_gram135 box251_gram140
theorem box251_gram134_checked : box251_gram134.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram114_right = true :=
  Tree.checkToFrom_split_eq box251_gram134_run box251_gram134_left_eq box251_gram134_right_eq box251_gram135_checked box251_gram140_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
