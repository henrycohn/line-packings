module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10.Bounds

/-! # Gram checks for row 27924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram16_right.bind (run row27924Orientation.signs 3 0xb8979783b753))).map Grid.toRows)
private def box27924_10_gram38_run0 : Option (Grid 12) := box27924_10_gram38_run0Rows.map Grid.ofRows
private theorem box27924_10_gram38_run0_eq : (box27924_10_gram16_right.bind (run row27924Orientation.signs 3 0xb8979783b753)) = box27924_10_gram38_run0 := by decide +kernel

private theorem box27924_10_gram38_run : box27924_10_gram16_right.bind (run row27924Orientation.signs 3 0xb8979783b753) = box27924_10_gram38_run0 :=
  box27924_10_gram38_run0_eq

private def box27924_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram38_run0 0 0 1 7 (-90975723021934) false).map Grid.toRows)
private def box27924_10_gram38_left : Option (Grid 12) := box27924_10_gram38_leftRows.map Grid.ofRows
private theorem box27924_10_gram38_left_eq : splitChild? row27924Orientation.signs box27924_10_gram38_run0 0 0 1 7 (-90975723021934) false = box27924_10_gram38_left := by decide +kernel

private def box27924_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram38_run0 0 0 1 7 (-90975723021934) true).map Grid.toRows)
private def box27924_10_gram38_right : Option (Grid 12) := box27924_10_gram38_rightRows.map Grid.ofRows
private theorem box27924_10_gram38_right_eq : splitChild? row27924Orientation.signs box27924_10_gram38_run0 0 0 1 7 (-90975723021934) true = box27924_10_gram38_right := by decide +kernel

private def box27924_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram38_left.bind (run row27924Orientation.signs 16 0x2130321091525021213032109273213032109283213032102130547182713271))).map Grid.toRows)
private def box27924_10_gram39_run0 : Option (Grid 12) := box27924_10_gram39_run0Rows.map Grid.ofRows
private theorem box27924_10_gram39_run0_eq : (box27924_10_gram38_left.bind (run row27924Orientation.signs 16 0x2130321091525021213032109273213032109283213032102130547182713271)) = box27924_10_gram39_run0 := by decide +kernel

private theorem box27924_10_gram39_run : box27924_10_gram38_left.bind (run row27924Orientation.signs 16 0x2130321091525021213032109273213032109283213032102130547182713271) = box27924_10_gram39_run0 :=
  box27924_10_gram39_run0_eq

private def box27924_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram39_run0 0 0 3 7 (81270716629914) false).map Grid.toRows)
private def box27924_10_gram39_left : Option (Grid 12) := box27924_10_gram39_leftRows.map Grid.ofRows
private theorem box27924_10_gram39_left_eq : splitChild? row27924Orientation.signs box27924_10_gram39_run0 0 0 3 7 (81270716629914) false = box27924_10_gram39_left := by decide +kernel

private def box27924_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram39_run0 0 0 3 7 (81270716629914) true).map Grid.toRows)
private def box27924_10_gram39_right : Option (Grid 12) := box27924_10_gram39_rightRows.map Grid.ofRows
private theorem box27924_10_gram39_right_eq : splitChild? row27924Orientation.signs box27924_10_gram39_run0 0 0 3 7 (81270716629914) true = box27924_10_gram39_right := by decide +kernel

private def box27924_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273))).map Grid.toRows)
private def box27924_10_gram40_run0 : Option (Grid 12) := box27924_10_gram40_run0Rows.map Grid.ofRows
private theorem box27924_10_gram40_run0_eq : (box27924_10_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273)) = box27924_10_gram40_run0 := by decide +kernel

private theorem box27924_10_gram40_run : box27924_10_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273) = box27924_10_gram40_run0 :=
  box27924_10_gram40_run0_eq

private def box27924_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram40_run0 0 0 1 7 (-102070723714881) false).map Grid.toRows)
private def box27924_10_gram40_left : Option (Grid 12) := box27924_10_gram40_leftRows.map Grid.ofRows
private theorem box27924_10_gram40_left_eq : splitChild? row27924Orientation.signs box27924_10_gram40_run0 0 0 1 7 (-102070723714881) false = box27924_10_gram40_left := by decide +kernel

private def box27924_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram40_run0 0 0 1 7 (-102070723714881) true).map Grid.toRows)
private def box27924_10_gram40_right : Option (Grid 12) := box27924_10_gram40_rightRows.map Grid.ofRows
private theorem box27924_10_gram40_right_eq : splitChild? row27924Orientation.signs box27924_10_gram40_run0 0 0 1 7 (-102070723714881) true = box27924_10_gram40_right := by decide +kernel

private def box27924_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram40_left.bind (run row27924Orientation.signs 32 0x91a2a19292a1a281a2b6a1849273b2538471ba90213032105287a08485738173b0738073b753847185415341a041403121308193917354714371827132717031))).map Grid.toRows)
private def box27924_10_gram41_run0 : Option (Grid 12) := box27924_10_gram41_run0Rows.map Grid.ofRows
private theorem box27924_10_gram41_run0_eq : (box27924_10_gram40_left.bind (run row27924Orientation.signs 32 0x91a2a19292a1a281a2b6a1849273b2538471ba90213032105287a08485738173b0738073b753847185415341a041403121308193917354714371827132717031)) = box27924_10_gram41_run0 := by decide +kernel

private theorem box27924_10_gram41_run : box27924_10_gram40_left.bind (run row27924Orientation.signs 32 0x91a2a19292a1a281a2b6a1849273b2538471ba90213032105287a08485738173b0738073b753847185415341a041403121308193917354714371827132717031) = box27924_10_gram41_run0 :=
  box27924_10_gram41_run0_eq

def box27924_10_gram41 : Tree 12 := .close 32 0x91a2a19292a1a281a2b6a1849273b2538471ba90213032105287a08485738173b0738073b753847185415341a041403121308193917354714371827132717031
private theorem box27924_10_gram41_checked : box27924_10_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram41_run (by decide +kernel)

private def box27924_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram40_right.bind (run row27924Orientation.signs 32 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791a391a281a2b6b2a6a574a174b253a791a281ba90b0975287a584a184a084a57495738573b753a791857184715341a04140319173817390738073547143717031))).map Grid.toRows)
private def box27924_10_gram42_run0 : Option (Grid 12) := box27924_10_gram42_run0Rows.map Grid.ofRows
private theorem box27924_10_gram42_run0_eq : (box27924_10_gram40_right.bind (run row27924Orientation.signs 32 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791a391a281a2b6b2a6a574a174b253a791a281ba90b0975287a584a184a084a57495738573b753a791857184715341a04140319173817390738073547143717031)) = box27924_10_gram42_run0 := by decide +kernel

private def box27924_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram42_run0.bind (run row27924Orientation.signs 31 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791))).map Grid.toRows)
private def box27924_10_gram42_run32 : Option (Grid 12) := box27924_10_gram42_run32Rows.map Grid.ofRows
private theorem box27924_10_gram42_run32_eq : (box27924_10_gram42_run0.bind (run row27924Orientation.signs 31 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791)) = box27924_10_gram42_run32 := by decide +kernel

private theorem box27924_10_gram42_run : box27924_10_gram40_right.bind (run row27924Orientation.signs 63 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791a391a281a2b6b2a6a574a174b253a791a281ba90b0975287a584a184a084a57495738573b753a791857184715341a04140319173817390738073547143717031) = box27924_10_gram42_run32 :=
  run_from_eq row27924Orientation.signs 32 31 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791a391a281a2b6b2a6a574a174b253a791a281ba90b0975287a584a184a084a57495738573b753a791857184715341a04140319173817390738073547143717031 box27924_10_gram42_run0_eq (box27924_10_gram42_run32_eq)

def box27924_10_gram42 : Tree 12 := .close 63 0xba62ba52a28182715271a5212130321021a932b7a2b692b6b2a6a174a5b3a793ba53ba62a352b732a391a28196baa5b9a2b6b2a6a174ba53ba62a352a791a391a281a2b6b2a6a574a174b253a791a281ba90b0975287a584a184a084a57495738573b753a791857184715341a04140319173817390738073547143717031
private theorem box27924_10_gram42_checked : box27924_10_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram42_run (by decide +kernel)

def box27924_10_gram40 : Tree 12 := .split 5 0x92734350859797838273 1 7 (-102070723714881) box27924_10_gram41 box27924_10_gram42
private theorem box27924_10_gram40_checked : box27924_10_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram40_run box27924_10_gram40_left_eq box27924_10_gram40_right_eq box27924_10_gram41_checked box27924_10_gram42_checked

private def box27924_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram39_right.bind (run row27924Orientation.signs 32 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba9043502130612032105097a184a0848193957382739173b073907380738672a062615260527032a28152714031502143502130321076b9978382732173437132717031))).map Grid.toRows)
private def box27924_10_gram43_run0 : Option (Grid 12) := box27924_10_gram43_run0Rows.map Grid.ofRows
private theorem box27924_10_gram43_run0_eq : (box27924_10_gram39_right.bind (run row27924Orientation.signs 32 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba9043502130612032105097a184a0848193957382739173b073907380738672a062615260527032a28152714031502143502130321076b9978382732173437132717031)) = box27924_10_gram43_run0 := by decide +kernel

private def box27924_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram43_run0.bind (run row27924Orientation.signs 32 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba904350))).map Grid.toRows)
private def box27924_10_gram43_run32 : Option (Grid 12) := box27924_10_gram43_run32Rows.map Grid.ofRows
private theorem box27924_10_gram43_run32_eq : (box27924_10_gram43_run0.bind (run row27924Orientation.signs 32 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba904350)) = box27924_10_gram43_run32 := by decide +kernel

private def box27924_10_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram43_run32.bind (run row27924Orientation.signs 11 0x91a2a1929132a281a2b692b6b2a6a17496739273b253))).map Grid.toRows)
private def box27924_10_gram43_run64 : Option (Grid 12) := box27924_10_gram43_run64Rows.map Grid.ofRows
private theorem box27924_10_gram43_run64_eq : (box27924_10_gram43_run32.bind (run row27924Orientation.signs 11 0x91a2a1929132a281a2b692b6b2a6a17496739273b253)) = box27924_10_gram43_run64 := by decide +kernel

private theorem box27924_10_gram43_run : box27924_10_gram39_right.bind (run row27924Orientation.signs 75 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba9043502130612032105097a184a0848193957382739173b073907380738672a062615260527032a28152714031502143502130321076b9978382732173437132717031) = box27924_10_gram43_run64 :=
  run_from_eq row27924Orientation.signs 32 43 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba9043502130612032105097a184a0848193957382739173b073907380738672a062615260527032a28152714031502143502130321076b9978382732173437132717031 box27924_10_gram43_run0_eq (run_from_eq row27924Orientation.signs 32 11 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba904350 box27924_10_gram43_run32_eq (box27924_10_gram43_run64_eq))

def box27924_10_gram43 : Tree 12 := .close 75 0x91a2a1929132a281a2b692b6b2a6a17496739273b25376a2ba628132a281527163215321ba90a79021306320321061a8b2a6a184a0848273b0739073b753b253a062605281327032a2815271403186215321ba9043502130612032105097a184a0848193957382739173b073907380738672a062615260527032a28152714031502143502130321076b9978382732173437132717031
private theorem box27924_10_gram43_checked : box27924_10_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram43_run (by decide +kernel)

def box27924_10_gram39 : Tree 12 := .split 16 0x2130321091525021213032109273213032109283213032102130547182713271 3 7 (81270716629914) box27924_10_gram40 box27924_10_gram43
private theorem box27924_10_gram39_checked : box27924_10_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram39_run box27924_10_gram39_left_eq box27924_10_gram39_right_eq box27924_10_gram40_checked box27924_10_gram43_checked

private def box27924_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram38_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_10_gram44_run0 : Option (Grid 12) := box27924_10_gram44_run0Rows.map Grid.ofRows
private theorem box27924_10_gram44_run0_eq : (box27924_10_gram38_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_10_gram44_run0 := by decide +kernel

private theorem box27924_10_gram44_run : box27924_10_gram38_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_10_gram44_run0 :=
  box27924_10_gram44_run0_eq

private def box27924_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram44_run0 0 0 3 7 (81270716629914) false).map Grid.toRows)
private def box27924_10_gram44_left : Option (Grid 12) := box27924_10_gram44_leftRows.map Grid.ofRows
private theorem box27924_10_gram44_left_eq : splitChild? row27924Orientation.signs box27924_10_gram44_run0 0 0 3 7 (81270716629914) false = box27924_10_gram44_left := by decide +kernel

private def box27924_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram44_run0 0 0 3 7 (81270716629914) true).map Grid.toRows)
private def box27924_10_gram44_right : Option (Grid 12) := box27924_10_gram44_rightRows.map Grid.ofRows
private theorem box27924_10_gram44_right_eq : splitChild? row27924Orientation.signs box27924_10_gram44_run0 0 0 3 7 (81270716629914) true = box27924_10_gram44_right := by decide +kernel

private def box27924_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram44_left.bind (run row27924Orientation.signs 8 0xa04192874375a1849783827381735371))).map Grid.toRows)
private def box27924_10_gram45_run0 : Option (Grid 12) := box27924_10_gram45_run0Rows.map Grid.ofRows
private theorem box27924_10_gram45_run0_eq : (box27924_10_gram44_left.bind (run row27924Orientation.signs 8 0xa04192874375a1849783827381735371)) = box27924_10_gram45_run0 := by decide +kernel

private theorem box27924_10_gram45_run : box27924_10_gram44_left.bind (run row27924Orientation.signs 8 0xa04192874375a1849783827381735371) = box27924_10_gram45_run0 :=
  box27924_10_gram45_run0_eq

private def box27924_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram45_run0 0 0 1 7 (-79880722328987) false).map Grid.toRows)
private def box27924_10_gram45_left : Option (Grid 12) := box27924_10_gram45_leftRows.map Grid.ofRows
private theorem box27924_10_gram45_left_eq : splitChild? row27924Orientation.signs box27924_10_gram45_run0 0 0 1 7 (-79880722328987) false = box27924_10_gram45_left := by decide +kernel

private def box27924_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram45_run0 0 0 1 7 (-79880722328987) true).map Grid.toRows)
private def box27924_10_gram45_right : Option (Grid 12) := box27924_10_gram45_rightRows.map Grid.ofRows
private theorem box27924_10_gram45_right_eq : splitChild? row27924Orientation.signs box27924_10_gram45_run0 0 0 1 7 (-79880722328987) true = box27924_10_gram45_right := by decide +kernel

private def box27924_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram45_left.bind (run row27924Orientation.signs 30 0xa2b6a574a174ba53a791a391a781a574a174a791a174a791a174a791a784a184a084b273b75384715341327091738173807354714371827132717031))).map Grid.toRows)
private def box27924_10_gram46_run0 : Option (Grid 12) := box27924_10_gram46_run0Rows.map Grid.ofRows
private theorem box27924_10_gram46_run0_eq : (box27924_10_gram45_left.bind (run row27924Orientation.signs 30 0xa2b6a574a174ba53a791a391a781a574a174a791a174a791a174a791a784a184a084b273b75384715341327091738173807354714371827132717031)) = box27924_10_gram46_run0 := by decide +kernel

private theorem box27924_10_gram46_run : box27924_10_gram45_left.bind (run row27924Orientation.signs 30 0xa2b6a574a174ba53a791a391a781a574a174a791a174a791a174a791a784a184a084b273b75384715341327091738173807354714371827132717031) = box27924_10_gram46_run0 :=
  box27924_10_gram46_run0_eq

private def box27924_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram46_run0 0 0 3 7 (71793217002303) false).map Grid.toRows)
private def box27924_10_gram46_left : Option (Grid 12) := box27924_10_gram46_leftRows.map Grid.ofRows
private theorem box27924_10_gram46_left_eq : splitChild? row27924Orientation.signs box27924_10_gram46_run0 0 0 3 7 (71793217002303) false = box27924_10_gram46_left := by decide +kernel

private def box27924_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram46_run0 0 0 3 7 (71793217002303) true).map Grid.toRows)
private def box27924_10_gram46_right : Option (Grid 12) := box27924_10_gram46_rightRows.map Grid.ofRows
private theorem box27924_10_gram46_right_eq : splitChild? row27924Orientation.signs box27924_10_gram46_run0 0 0 3 7 (71793217002303) true = box27924_10_gram46_right := by decide +kernel

private def box27924_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram46_left.bind (run row27924Orientation.signs 22 0xa092a072907292a1a091a281927121809270a2b69783b2738273917390738073ba53b753a352a39170313270))).map Grid.toRows)
private def box27924_10_gram47_run0 : Option (Grid 12) := box27924_10_gram47_run0Rows.map Grid.ofRows
private theorem box27924_10_gram47_run0_eq : (box27924_10_gram46_left.bind (run row27924Orientation.signs 22 0xa092a072907292a1a091a281927121809270a2b69783b2738273917390738073ba53b753a352a39170313270)) = box27924_10_gram47_run0 := by decide +kernel

private theorem box27924_10_gram47_run : box27924_10_gram46_left.bind (run row27924Orientation.signs 22 0xa092a072907292a1a091a281927121809270a2b69783b2738273917390738073ba53b753a352a39170313270) = box27924_10_gram47_run0 :=
  box27924_10_gram47_run0_eq

def box27924_10_gram47 : Tree 12 := .close 22 0xa092a072907292a1a091a281927121809270a2b69783b2738273917390738073ba53b753a352a39170313270
private theorem box27924_10_gram47_checked : box27924_10_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram47_run (by decide +kernel)

private def box27924_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram46_right.bind (run row27924Orientation.signs 20 0x90a4a072a791a781a281947140312180a2b69783b273827391738173907380734371327170313270))).map Grid.toRows)
private def box27924_10_gram48_run0 : Option (Grid 12) := box27924_10_gram48_run0Rows.map Grid.ofRows
private theorem box27924_10_gram48_run0_eq : (box27924_10_gram46_right.bind (run row27924Orientation.signs 20 0x90a4a072a791a781a281947140312180a2b69783b273827391738173907380734371327170313270)) = box27924_10_gram48_run0 := by decide +kernel

private theorem box27924_10_gram48_run : box27924_10_gram46_right.bind (run row27924Orientation.signs 20 0x90a4a072a791a781a281947140312180a2b69783b273827391738173907380734371327170313270) = box27924_10_gram48_run0 :=
  box27924_10_gram48_run0_eq

def box27924_10_gram48 : Tree 12 := .close 20 0x90a4a072a791a781a281947140312180a2b69783b273827391738173907380734371327170313270
private theorem box27924_10_gram48_checked : box27924_10_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram48_run (by decide +kernel)

def box27924_10_gram46 : Tree 12 := .split 30 0xa2b6a574a174ba53a791a391a781a574a174a791a174a791a174a791a784a184a084b273b75384715341327091738173807354714371827132717031 3 7 (71793217002303) box27924_10_gram47 box27924_10_gram48
private theorem box27924_10_gram46_checked : box27924_10_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram46_run box27924_10_gram46_left_eq box27924_10_gram46_right_eq box27924_10_gram47_checked box27924_10_gram48_checked

private def box27924_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram45_right.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84a574a174ba53a791b475a784a184a574a174b873b273927382732173b073b753a791947184715341a04140313270b097a1849173817390738471547143717031))).map Grid.toRows)
private def box27924_10_gram49_run0 : Option (Grid 12) := box27924_10_gram49_run0Rows.map Grid.ofRows
private theorem box27924_10_gram49_run0_eq : (box27924_10_gram45_right.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84a574a174ba53a791b475a784a184a574a174b873b273927382732173b073b753a791947184715341a04140313270b097a1849173817390738471547143717031)) = box27924_10_gram49_run0 := by decide +kernel

private def box27924_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram49_run0.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84))).map Grid.toRows)
private def box27924_10_gram49_run32 : Option (Grid 12) := box27924_10_gram49_run32Rows.map Grid.ofRows
private theorem box27924_10_gram49_run32_eq : (box27924_10_gram49_run0.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84)) = box27924_10_gram49_run32 := by decide +kernel

private def box27924_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram49_run32.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352))).map Grid.toRows)
private def box27924_10_gram49_run64 : Option (Grid 12) := box27924_10_gram49_run64Rows.map Grid.ofRows
private theorem box27924_10_gram49_run64_eq : (box27924_10_gram49_run32.bind (run row27924Orientation.signs 32 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352)) = box27924_10_gram49_run64 := by decide +kernel

private def box27924_10_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram49_run64.bind (run row27924Orientation.signs 2 0x92a0a290))).map Grid.toRows)
private def box27924_10_gram49_run96 : Option (Grid 12) := box27924_10_gram49_run96Rows.map Grid.ofRows
private theorem box27924_10_gram49_run96_eq : (box27924_10_gram49_run64.bind (run row27924Orientation.signs 2 0x92a0a290)) = box27924_10_gram49_run96 := by decide +kernel

private theorem box27924_10_gram49_run : box27924_10_gram45_right.bind (run row27924Orientation.signs 98 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84a574a174ba53a791b475a784a184a574a174b873b273927382732173b073b753a791947184715341a04140313270b097a1849173817390738471547143717031) = box27924_10_gram49_run96 :=
  run_from_eq row27924Orientation.signs 32 66 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84a574a174ba53a791b475a784a184a574a174b873b273927382732173b073b753a791947184715341a04140313270b097a1849173817390738471547143717031 box27924_10_gram49_run0_eq (run_from_eq row27924Orientation.signs 32 34 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84 box27924_10_gram49_run32_eq (run_from_eq row27924Orientation.signs 32 2 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352 box27924_10_gram49_run64_eq (box27924_10_gram49_run96_eq)))

def box27924_10_gram49 : Tree 12 := .close 98 0x92a0a290921021a9a2b692b590a4a0949574a1749174a072a791a28194a0a1902190ba40a740a2b692b6b2a6a072a2812190ba40a740a2b692b6b2a6a174ba53a072a352a791a391a091a781a281a2b6a574a174ba53a352a791a391a781a281a2b6a574a174ba53a352a791a391a781a2b6a574a174ba53a352a791a391a281a2b6ba84a574a174ba53a791b475a784a184a574a174b873b273927382732173b073b753a791947184715341a04140313270b097a1849173817390738471547143717031
private theorem box27924_10_gram49_checked : box27924_10_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram49_run (by decide +kernel)

def box27924_10_gram45 : Tree 12 := .split 8 0xa04192874375a1849783827381735371 1 7 (-79880722328987) box27924_10_gram46 box27924_10_gram49
private theorem box27924_10_gram45_checked : box27924_10_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram45_run box27924_10_gram45_left_eq box27924_10_gram45_right_eq box27924_10_gram46_checked box27924_10_gram49_checked

private def box27924_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram44_right.bind (run row27924Orientation.signs 8 0x32105021213032102130978392833271))).map Grid.toRows)
private def box27924_10_gram50_run0 : Option (Grid 12) := box27924_10_gram50_run0Rows.map Grid.ofRows
private theorem box27924_10_gram50_run0_eq : (box27924_10_gram44_right.bind (run row27924Orientation.signs 8 0x32105021213032102130978392833271)) = box27924_10_gram50_run0 := by decide +kernel

private theorem box27924_10_gram50_run : box27924_10_gram44_right.bind (run row27924Orientation.signs 8 0x32105021213032102130978392833271) = box27924_10_gram50_run0 :=
  box27924_10_gram50_run0_eq

private def box27924_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram50_run0 0 0 1 7 (-79880722328987) false).map Grid.toRows)
private def box27924_10_gram50_left : Option (Grid 12) := box27924_10_gram50_leftRows.map Grid.ofRows
private theorem box27924_10_gram50_left_eq : splitChild? row27924Orientation.signs box27924_10_gram50_run0 0 0 1 7 (-79880722328987) false = box27924_10_gram50_left := by decide +kernel

private def box27924_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram50_run0 0 0 1 7 (-79880722328987) true).map Grid.toRows)
private def box27924_10_gram50_right : Option (Grid 12) := box27924_10_gram50_rightRows.map Grid.ofRows
private theorem box27924_10_gram50_right_eq : splitChild? row27924Orientation.signs box27924_10_gram50_run0 0 0 1 7 (-79880722328987) true = box27924_10_gram50_right := by decide +kernel

private def box27924_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram50_left.bind (run row27924Orientation.signs 32 0xb2a6ba62a281b2a68273b253ba62a281527121303210b2a68273b2535271ba9021303210a084a574a062a781a281403121303210a184847143714350213082738173b0738073b7535043547153714371827132717031))).map Grid.toRows)
private def box27924_10_gram51_run0 : Option (Grid 12) := box27924_10_gram51_run0Rows.map Grid.ofRows
private theorem box27924_10_gram51_run0_eq : (box27924_10_gram50_left.bind (run row27924Orientation.signs 32 0xb2a6ba62a281b2a68273b253ba62a281527121303210b2a68273b2535271ba9021303210a084a574a062a781a281403121303210a184847143714350213082738173b0738073b7535043547153714371827132717031)) = box27924_10_gram51_run0 := by decide +kernel

private def box27924_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram51_run0.bind (run row27924Orientation.signs 11 0xb2a6ba62a281b2a68273b253ba62a281527121303210))).map Grid.toRows)
private def box27924_10_gram51_run32 : Option (Grid 12) := box27924_10_gram51_run32Rows.map Grid.ofRows
private theorem box27924_10_gram51_run32_eq : (box27924_10_gram51_run0.bind (run row27924Orientation.signs 11 0xb2a6ba62a281b2a68273b253ba62a281527121303210)) = box27924_10_gram51_run32 := by decide +kernel

private theorem box27924_10_gram51_run : box27924_10_gram50_left.bind (run row27924Orientation.signs 43 0xb2a6ba62a281b2a68273b253ba62a281527121303210b2a68273b2535271ba9021303210a084a574a062a781a281403121303210a184847143714350213082738173b0738073b7535043547153714371827132717031) = box27924_10_gram51_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xb2a6ba62a281b2a68273b253ba62a281527121303210b2a68273b2535271ba9021303210a084a574a062a781a281403121303210a184847143714350213082738173b0738073b7535043547153714371827132717031 box27924_10_gram51_run0_eq (box27924_10_gram51_run32_eq)

private def box27924_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram51_run32 0 0 3 7 (90748216257525) false).map Grid.toRows)
private def box27924_10_gram51_left : Option (Grid 12) := box27924_10_gram51_leftRows.map Grid.ofRows
private theorem box27924_10_gram51_left_eq : splitChild? row27924Orientation.signs box27924_10_gram51_run32 0 0 3 7 (90748216257525) false = box27924_10_gram51_left := by decide +kernel

private def box27924_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram51_run32 0 0 3 7 (90748216257525) true).map Grid.toRows)
private def box27924_10_gram51_right : Option (Grid 12) := box27924_10_gram51_rightRows.map Grid.ofRows
private theorem box27924_10_gram51_right_eq : splitChild? row27924Orientation.signs box27924_10_gram51_run32 0 0 3 7 (90748216257525) true = box27924_10_gram51_right := by decide +kernel

private def box27924_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram51_left.bind (run row27924Orientation.signs 30 0x21a8a2b6ba84a174b4a3b873b273b753ba43ba62a352a791a391a2818471b397a2b6b2a6b475a1849783b273827391738173b753ba62b73253714371))).map Grid.toRows)
private def box27924_10_gram52_run0 : Option (Grid 12) := box27924_10_gram52_run0Rows.map Grid.ofRows
private theorem box27924_10_gram52_run0_eq : (box27924_10_gram51_left.bind (run row27924Orientation.signs 30 0x21a8a2b6ba84a174b4a3b873b273b753ba43ba62a352a791a391a2818471b397a2b6b2a6b475a1849783b273827391738173b753ba62b73253714371)) = box27924_10_gram52_run0 := by decide +kernel

private theorem box27924_10_gram52_run : box27924_10_gram51_left.bind (run row27924Orientation.signs 30 0x21a8a2b6ba84a174b4a3b873b273b753ba43ba62a352a791a391a2818471b397a2b6b2a6b475a1849783b273827391738173b753ba62b73253714371) = box27924_10_gram52_run0 :=
  box27924_10_gram52_run0_eq

def box27924_10_gram52 : Tree 12 := .close 30 0x21a8a2b6ba84a174b4a3b873b273b753ba43ba62a352a791a391a2818471b397a2b6b2a6b475a1849783b273827391738173b753ba62b73253714371
private theorem box27924_10_gram52_checked : box27924_10_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram52_run (by decide +kernel)

private def box27924_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram51_right.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba902130b397a184a084b7938193978382739173b0738073b75332717031))).map Grid.toRows)
private def box27924_10_gram53_run0 : Option (Grid 12) := box27924_10_gram53_run0Rows.map Grid.ofRows
private theorem box27924_10_gram53_run0_eq : (box27924_10_gram51_right.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba902130b397a184a084b7938193978382739173b0738073b75332717031)) = box27924_10_gram53_run0 := by decide +kernel

private theorem box27924_10_gram53_run : box27924_10_gram51_right.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba902130b397a184a084b7938193978382739173b0738073b75332717031) = box27924_10_gram53_run0 :=
  box27924_10_gram53_run0_eq

def box27924_10_gram53 : Tree 12 := .close 18 0xa2b6b273a281ba902130b397a184a084b7938193978382739173b0738073b75332717031
private theorem box27924_10_gram53_checked : box27924_10_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram53_run (by decide +kernel)

def box27924_10_gram51 : Tree 12 := .split 43 0xb2a6ba62a281b2a68273b253ba62a281527121303210b2a68273b2535271ba9021303210a084a574a062a781a281403121303210a184847143714350213082738173b0738073b7535043547153714371827132717031 3 7 (90748216257525) box27924_10_gram52 box27924_10_gram53
private theorem box27924_10_gram51_checked : box27924_10_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27924_10_gram51_run box27924_10_gram51_left_eq box27924_10_gram51_right_eq box27924_10_gram52_checked box27924_10_gram53_checked

private def box27924_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram50_right.bind (run row27924Orientation.signs 10 0xa174a791a39184714375a1849173817354715371))).map Grid.toRows)
private def box27924_10_gram54_run0 : Option (Grid 12) := box27924_10_gram54_run0Rows.map Grid.ofRows
private theorem box27924_10_gram54_run0_eq : (box27924_10_gram50_right.bind (run row27924Orientation.signs 10 0xa174a791a39184714375a1849173817354715371)) = box27924_10_gram54_run0 := by decide +kernel

private theorem box27924_10_gram54_run : box27924_10_gram50_right.bind (run row27924Orientation.signs 10 0xa174a791a39184714375a1849173817354715371) = box27924_10_gram54_run0 :=
  box27924_10_gram54_run0_eq

private def box27924_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram54_run0 0 0 3 7 (90748216257525) false).map Grid.toRows)
private def box27924_10_gram54_left : Option (Grid 12) := box27924_10_gram54_leftRows.map Grid.ofRows
private theorem box27924_10_gram54_left_eq : splitChild? row27924Orientation.signs box27924_10_gram54_run0 0 0 3 7 (90748216257525) false = box27924_10_gram54_left := by decide +kernel

private def box27924_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_10_gram54_run0 0 0 3 7 (90748216257525) true).map Grid.toRows)
private def box27924_10_gram54_right : Option (Grid 12) := box27924_10_gram54_rightRows.map Grid.ofRows
private theorem box27924_10_gram54_right_eq : splitChild? row27924Orientation.signs box27924_10_gram54_run0 0 0 3 7 (90748216257525) true = box27924_10_gram54_right := by decide +kernel

private def box27924_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram54_left.bind (run row27924Orientation.signs 29 0x21a9a2b692a5a574a1749573b2739273ba53a352a791a781a281927121803270b397a395a184a574978395738273917381738073b75353717031))).map Grid.toRows)
private def box27924_10_gram55_run0 : Option (Grid 12) := box27924_10_gram55_run0Rows.map Grid.ofRows
private theorem box27924_10_gram55_run0_eq : (box27924_10_gram54_left.bind (run row27924Orientation.signs 29 0x21a9a2b692a5a574a1749573b2739273ba53a352a791a781a281927121803270b397a395a184a574978395738273917381738073b75353717031)) = box27924_10_gram55_run0 := by decide +kernel

private theorem box27924_10_gram55_run : box27924_10_gram54_left.bind (run row27924Orientation.signs 29 0x21a9a2b692a5a574a1749573b2739273ba53a352a791a781a281927121803270b397a395a184a574978395738273917381738073b75353717031) = box27924_10_gram55_run0 :=
  box27924_10_gram55_run0_eq

def box27924_10_gram55 : Tree 12 := .close 29 0x21a9a2b692a5a574a1749573b2739273ba53a352a791a781a281927121803270b397a395a184a574978395738273917381738073b75353717031
private theorem box27924_10_gram55_checked : box27924_10_gram55.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27924_10_gram55_run (by decide +kernel)

private def box27924_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram54_right.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a594759573b2739273b753ba43a281847192718271427142802180b397a395b475a184a574b79397839573827381738073b753a7915371437132717031))).map Grid.toRows)
private def box27924_10_gram56_run0 : Option (Grid 12) := box27924_10_gram56_run0Rows.map Grid.ofRows
private theorem box27924_10_gram56_run0_eq : (box27924_10_gram54_right.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a594759573b2739273b753ba43a281847192718271427142802180b397a395b475a184a574b79397839573827381738073b753a7915371437132717031)) = box27924_10_gram56_run0 := by decide +kernel

private def box27924_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_10_gram56_run0.bind (run row27924Orientation.signs 2 0x42a942a8))).map Grid.toRows)
private def box27924_10_gram56_run32 : Option (Grid 12) := box27924_10_gram56_run32Rows.map Grid.ofRows
private theorem box27924_10_gram56_run32_eq : (box27924_10_gram56_run0.bind (run row27924Orientation.signs 2 0x42a942a8)) = box27924_10_gram56_run32 := by decide +kernel

private theorem box27924_10_gram56_run : box27924_10_gram54_right.bind (run row27924Orientation.signs 34 0x42a942a8a2b692a594759573b2739273b753ba43a281847192718271427142802180b397a395b475a184a574b79397839573827381738073b753a7915371437132717031) = box27924_10_gram56_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x42a942a8a2b692a594759573b2739273b753ba43a281847192718271427142802180b397a395b475a184a574b79397839573827381738073b753a7915371437132717031 box27924_10_gram56_run0_eq (box27924_10_gram56_run32_eq)

def box27924_10_gram56 : Tree 12 := .close 34 0x42a942a8a2b692a594759573b2739273b753ba43a281847192718271427142802180b397a395b475a184a574b79397839573827381738073b753a7915371437132717031
private theorem box27924_10_gram56_checked : box27924_10_gram56.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27924_10_gram56_run (by decide +kernel)

def box27924_10_gram54 : Tree 12 := .split 10 0xa174a791a39184714375a1849173817354715371 3 7 (90748216257525) box27924_10_gram55 box27924_10_gram56
private theorem box27924_10_gram54_checked : box27924_10_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram54_run box27924_10_gram54_left_eq box27924_10_gram54_right_eq box27924_10_gram55_checked box27924_10_gram56_checked

def box27924_10_gram50 : Tree 12 := .split 8 0x32105021213032102130978392833271 1 7 (-79880722328987) box27924_10_gram51 box27924_10_gram54
private theorem box27924_10_gram50_checked : box27924_10_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram50_run box27924_10_gram50_left_eq box27924_10_gram50_right_eq box27924_10_gram51_checked box27924_10_gram54_checked

def box27924_10_gram44 : Tree 12 := .split 1 0x5471 3 7 (81270716629914) box27924_10_gram45 box27924_10_gram50
private theorem box27924_10_gram44_checked : box27924_10_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram44_run box27924_10_gram44_left_eq box27924_10_gram44_right_eq box27924_10_gram45_checked box27924_10_gram50_checked

def box27924_10_gram38 : Tree 12 := .split 3 0xb8979783b753 1 7 (-90975723021934) box27924_10_gram39 box27924_10_gram44
theorem box27924_10_gram38_checked : box27924_10_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_10_gram38_run box27924_10_gram38_left_eq box27924_10_gram38_right_eq box27924_10_gram39_checked box27924_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
