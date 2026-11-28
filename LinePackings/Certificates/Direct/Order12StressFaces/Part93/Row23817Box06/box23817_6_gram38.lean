module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.Bounds

/-! # Gram checks for row 23817 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_6_gram38_run : box23817_6_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram10_right

private def box23817_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_right 0 0 1 2 (82171175363008) false).map Grid.toRows)
private def box23817_6_gram38_left : Option (Grid 12) := box23817_6_gram38_leftRows.map Grid.ofRows
private theorem box23817_6_gram38_left_eq : splitChild? row23817Orientation.signs box23817_6_gram10_right 0 0 1 2 (82171175363008) false = box23817_6_gram38_left := by decide +kernel

private def box23817_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_right 0 0 1 2 (82171175363008) true).map Grid.toRows)
private def box23817_6_gram38_right : Option (Grid 12) := box23817_6_gram38_rightRows.map Grid.ofRows
private theorem box23817_6_gram38_right_eq : splitChild? row23817Orientation.signs box23817_6_gram10_right 0 0 1 2 (82171175363008) true = box23817_6_gram38_right := by decide +kernel

private def box23817_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram38_left.bind (run row23817Orientation.signs 14 0x63526052762153215021716032102160712021536052502161203210))).map Grid.toRows)
private def box23817_6_gram39_run0 : Option (Grid 12) := box23817_6_gram39_run0Rows.map Grid.ofRows
private theorem box23817_6_gram39_run0_eq : (box23817_6_gram38_left.bind (run row23817Orientation.signs 14 0x63526052762153215021716032102160712021536052502161203210)) = box23817_6_gram39_run0 := by decide +kernel

private theorem box23817_6_gram39_run : box23817_6_gram38_left.bind (run row23817Orientation.signs 14 0x63526052762153215021716032102160712021536052502161203210) = box23817_6_gram39_run0 :=
  box23817_6_gram39_run0_eq

private def box23817_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram39_run0 0 0 0 7 (187750729311879) false).map Grid.toRows)
private def box23817_6_gram39_left : Option (Grid 12) := box23817_6_gram39_leftRows.map Grid.ofRows
private theorem box23817_6_gram39_left_eq : splitChild? row23817Orientation.signs box23817_6_gram39_run0 0 0 0 7 (187750729311879) false = box23817_6_gram39_left := by decide +kernel

private def box23817_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram39_run0 0 0 0 7 (187750729311879) true).map Grid.toRows)
private def box23817_6_gram39_right : Option (Grid 12) := box23817_6_gram39_rightRows.map Grid.ofRows
private theorem box23817_6_gram39_right_eq : splitChild? row23817Orientation.signs box23817_6_gram39_run0 0 0 0 7 (187750729311879) true = box23817_6_gram39_right := by decide +kernel

private def box23817_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram39_left.bind (run row23817Orientation.signs 2 0x76217160))).map Grid.toRows)
private def box23817_6_gram40_run0 : Option (Grid 12) := box23817_6_gram40_run0Rows.map Grid.ofRows
private theorem box23817_6_gram40_run0_eq : (box23817_6_gram39_left.bind (run row23817Orientation.signs 2 0x76217160)) = box23817_6_gram40_run0 := by decide +kernel

private theorem box23817_6_gram40_run : box23817_6_gram39_left.bind (run row23817Orientation.signs 2 0x76217160) = box23817_6_gram40_run0 :=
  box23817_6_gram40_run0_eq

private def box23817_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram40_run0 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23817_6_gram40_left : Option (Grid 12) := box23817_6_gram40_leftRows.map Grid.ofRows
private theorem box23817_6_gram40_left_eq : splitChild? row23817Orientation.signs box23817_6_gram40_run0 0 0 1 2 (68622284221904) false = box23817_6_gram40_left := by decide +kernel

private def box23817_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram40_run0 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23817_6_gram40_right : Option (Grid 12) := box23817_6_gram40_rightRows.map Grid.ofRows
private theorem box23817_6_gram40_right_eq : splitChild? row23817Orientation.signs box23817_6_gram40_run0 0 0 1 2 (68622284221904) true = box23817_6_gram40_right := by decide +kernel

private def box23817_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram40_left.bind (run row23817Orientation.signs 32 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b32173214321502164b0b960b16071602160631085b6a576b2639163b063b38263526052b532813286718271546142613251762153215021916071602160712061204210))).map Grid.toRows)
private def box23817_6_gram41_run0 : Option (Grid 12) := box23817_6_gram41_run0Rows.map Grid.ofRows
private theorem box23817_6_gram41_run0_eq : (box23817_6_gram40_left.bind (run row23817Orientation.signs 32 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b32173214321502164b0b960b16071602160631085b6a576b2639163b063b38263526052b532813286718271546142613251762153215021916071602160712061204210)) = box23817_6_gram41_run0 := by decide +kernel

private def box23817_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram41_run0.bind (run row23817Orientation.signs 32 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b3217321))).map Grid.toRows)
private def box23817_6_gram41_run32 : Option (Grid 12) := box23817_6_gram41_run32Rows.map Grid.ofRows
private theorem box23817_6_gram41_run32_eq : (box23817_6_gram41_run0.bind (run row23817Orientation.signs 32 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b3217321)) = box23817_6_gram41_run32 := by decide +kernel

private def box23817_6_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram41_run32.bind (run row23817Orientation.signs 21 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b071602160))).map Grid.toRows)
private def box23817_6_gram41_run64 : Option (Grid 12) := box23817_6_gram41_run64Rows.map Grid.ofRows
private theorem box23817_6_gram41_run64_eq : (box23817_6_gram41_run32.bind (run row23817Orientation.signs 21 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b071602160)) = box23817_6_gram41_run64 := by decide +kernel

private theorem box23817_6_gram41_run : box23817_6_gram40_left.bind (run row23817Orientation.signs 85 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b32173214321502164b0b960b16071602160631085b6a576b2639163b063b38263526052b532813286718271546142613251762153215021916071602160712061204210) = box23817_6_gram41_run64 :=
  run_from_eq row23817Orientation.signs 32 53 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b32173214321502164b0b960b16071602160631085b6a576b2639163b063b38263526052b532813286718271546142613251762153215021916071602160712061204210 box23817_6_gram41_run0_eq (run_from_eq row23817Orientation.signs 32 21 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b3217321 box23817_6_gram41_run32_eq (box23817_6_gram41_run64_eq))

def box23817_6_gram41 : Tree 12 := .close 85 0xa064a05454b3a693a593a643a54343b2b382a0729562a3428271426140619231432164b043b0716021606310531042a7a395a584a284a87454b392b382b3b963b263b063a54384b243b2b382a37291626052b532853284328132827174614261406192317621b32173214321502164b0b960b16071602160631085b6a576b2639163b063b38263526052b532813286718271546142613251762153215021916071602160712061204210
private theorem box23817_6_gram41_checked : box23817_6_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram41_run (by decide +kernel)

private def box23817_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram40_right.bind (run row23817Orientation.signs 32 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0b382b13281328271b261b061b13281328271762143217160b382a3728132827142614251762173217160a276b362b16263526152605276215321502171203210))).map Grid.toRows)
private def box23817_6_gram42_run0 : Option (Grid 12) := box23817_6_gram42_run0Rows.map Grid.ofRows
private theorem box23817_6_gram42_run0_eq : (box23817_6_gram40_right.bind (run row23817Orientation.signs 32 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0b382b13281328271b261b061b13281328271762143217160b382a3728132827142614251762173217160a276b362b16263526152605276215321502171203210)) = box23817_6_gram42_run0 := by decide +kernel

private def box23817_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram42_run0.bind (run row23817Orientation.signs 24 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0))).map Grid.toRows)
private def box23817_6_gram42_run32 : Option (Grid 12) := box23817_6_gram42_run32Rows.map Grid.ofRows
private theorem box23817_6_gram42_run32_eq : (box23817_6_gram42_run0.bind (run row23817Orientation.signs 24 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0)) = box23817_6_gram42_run32 := by decide +kernel

private theorem box23817_6_gram42_run : box23817_6_gram40_right.bind (run row23817Orientation.signs 56 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0b382b13281328271b261b061b13281328271762143217160b382a3728132827142614251762173217160a276b362b16263526152605276215321502171203210) = box23817_6_gram42_run32 :=
  run_from_eq row23817Orientation.signs 32 24 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0b382b13281328271b261b061b13281328271762143217160b382a3728132827142614251762173217160a276b362b16263526152605276215321502171203210 box23817_6_gram42_run0_eq (box23817_6_gram42_run32_eq)

private def box23817_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram42_run32 0 0 0 7 (178439126724297) false).map Grid.toRows)
private def box23817_6_gram42_left : Option (Grid 12) := box23817_6_gram42_leftRows.map Grid.ofRows
private theorem box23817_6_gram42_left_eq : splitChild? row23817Orientation.signs box23817_6_gram42_run32 0 0 0 7 (178439126724297) false = box23817_6_gram42_left := by decide +kernel

private def box23817_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram42_run32 0 0 0 7 (178439126724297) true).map Grid.toRows)
private def box23817_6_gram42_right : Option (Grid 12) := box23817_6_gram42_rightRows.map Grid.ofRows
private theorem box23817_6_gram42_right_eq : splitChild? row23817Orientation.signs box23817_6_gram42_run32 0 0 0 7 (178439126724297) true = box23817_6_gram42_right := by decide +kernel

private def box23817_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram42_left.bind (run row23817Orientation.signs 7 0xb061406164b0b132406164b0b382))).map Grid.toRows)
private def box23817_6_gram43_run0 : Option (Grid 12) := box23817_6_gram43_run0Rows.map Grid.ofRows
private theorem box23817_6_gram43_run0_eq : (box23817_6_gram42_left.bind (run row23817Orientation.signs 7 0xb061406164b0b132406164b0b382)) = box23817_6_gram43_run0 := by decide +kernel

private theorem box23817_6_gram43_run : box23817_6_gram42_left.bind (run row23817Orientation.signs 7 0xb061406164b0b132406164b0b382) = box23817_6_gram43_run0 :=
  box23817_6_gram43_run0_eq

private def box23817_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram43_run0 0 0 1 2 (75396729792456) false).map Grid.toRows)
private def box23817_6_gram43_left : Option (Grid 12) := box23817_6_gram43_leftRows.map Grid.ofRows
private theorem box23817_6_gram43_left_eq : splitChild? row23817Orientation.signs box23817_6_gram43_run0 0 0 1 2 (75396729792456) false = box23817_6_gram43_left := by decide +kernel

private def box23817_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram43_run0 0 0 1 2 (75396729792456) true).map Grid.toRows)
private def box23817_6_gram43_right : Option (Grid 12) := box23817_6_gram43_rightRows.map Grid.ofRows
private theorem box23817_6_gram43_right_eq : splitChild? row23817Orientation.signs box23817_6_gram43_run0 0 0 1 2 (75396729792456) true = box23817_6_gram43_right := by decide +kernel

private def box23817_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram43_left.bind (run row23817Orientation.signs 24 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526152605275328271746173215321502171203210))).map Grid.toRows)
private def box23817_6_gram44_run0 : Option (Grid 12) := box23817_6_gram44_run0Rows.map Grid.ofRows
private theorem box23817_6_gram44_run0_eq : (box23817_6_gram43_left.bind (run row23817Orientation.signs 24 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526152605275328271746173215321502171203210)) = box23817_6_gram44_run0 := by decide +kernel

private theorem box23817_6_gram44_run : box23817_6_gram43_left.bind (run row23817Orientation.signs 24 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526152605275328271746173215321502171203210) = box23817_6_gram44_run0 :=
  box23817_6_gram44_run0_eq

def box23817_6_gram44 : Tree 12 := .close 24 0x74a994a797a47461762194b064b094a7b963b0639753b382b36263526152605275328271746173215321502171203210
private theorem box23817_6_gram44_checked : box23817_6_gram44.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram44_run (by decide +kernel)

private def box23817_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram43_right.bind (run row23817Orientation.signs 27 0x74a994a797a4746194b064b094a7b9639753b382b362b062635261526052753282717461b2614061762173215321502164b071203210))).map Grid.toRows)
private def box23817_6_gram45_run0 : Option (Grid 12) := box23817_6_gram45_run0Rows.map Grid.ofRows
private theorem box23817_6_gram45_run0_eq : (box23817_6_gram43_right.bind (run row23817Orientation.signs 27 0x74a994a797a4746194b064b094a7b9639753b382b362b062635261526052753282717461b2614061762173215321502164b071203210)) = box23817_6_gram45_run0 := by decide +kernel

private theorem box23817_6_gram45_run : box23817_6_gram43_right.bind (run row23817Orientation.signs 27 0x74a994a797a4746194b064b094a7b9639753b382b362b062635261526052753282717461b2614061762173215321502164b071203210) = box23817_6_gram45_run0 :=
  box23817_6_gram45_run0_eq

def box23817_6_gram45 : Tree 12 := .close 27 0x74a994a797a4746194b064b094a7b9639753b382b362b062635261526052753282717461b2614061762173215321502164b071203210
private theorem box23817_6_gram45_checked : box23817_6_gram45.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram45_run (by decide +kernel)

def box23817_6_gram43 : Tree 12 := .split 7 0xb061406164b0b132406164b0b382 1 2 (75396729792456) box23817_6_gram44 box23817_6_gram45
private theorem box23817_6_gram43_checked : box23817_6_gram43.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram43_run box23817_6_gram43_left_eq box23817_6_gram43_right_eq box23817_6_gram44_checked box23817_6_gram45_checked

private def box23817_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram42_right.bind (run row23817Orientation.signs 32 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061a641762164b07160b263a243b04343b2b382a372b13281328271406176217321716042b3b963b263a24343b2b382a37281328271b26142617621732164b07160))).map Grid.toRows)
private def box23817_6_gram46_run0 : Option (Grid 12) := box23817_6_gram46_run0Rows.map Grid.ofRows
private theorem box23817_6_gram46_run0_eq : (box23817_6_gram42_right.bind (run row23817Orientation.signs 32 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061a641762164b07160b263a243b04343b2b382a372b13281328271406176217321716042b3b963b263a24343b2b382a37281328271b26142617621732164b07160)) = box23817_6_gram46_run0 := by decide +kernel

private def box23817_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram46_run0.bind (run row23817Orientation.signs 20 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061))).map Grid.toRows)
private def box23817_6_gram46_run32 : Option (Grid 12) := box23817_6_gram46_run32Rows.map Grid.ofRows
private theorem box23817_6_gram46_run32_eq : (box23817_6_gram46_run0.bind (run row23817Orientation.signs 20 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061)) = box23817_6_gram46_run32 := by decide +kernel

private theorem box23817_6_gram46_run : box23817_6_gram42_right.bind (run row23817Orientation.signs 52 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061a641762164b07160b263a243b04343b2b382a372b13281328271406176217321716042b3b963b263a24343b2b382a37281328271b26142617621732164b07160) = box23817_6_gram46_run32 :=
  run_from_eq row23817Orientation.signs 32 20 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061a641762164b07160b263a243b04343b2b382a372b13281328271406176217321716042b3b963b263a24343b2b382a37281328271b26142617621732164b07160 box23817_6_gram46_run0_eq (box23817_6_gram46_run32_eq)

def box23817_6_gram46 : Tree 12 := .close 52 0xa176a1b4b132b261a641762164b0ba90a6907160a1b490b3b953b382a172a072b1328271b0614061a641762164b07160b263a243b04343b2b382a372b13281328271406176217321716042b3b963b263a24343b2b382a37281328271b26142617621732164b07160
private theorem box23817_6_gram46_checked : box23817_6_gram46.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram46_run (by decide +kernel)

def box23817_6_gram42 : Tree 12 := .split 56 0xa243b13281328271b2614261b061406164b0b13281328271b261b061406164b0b382b13281328271b261b061406164b0b382b13281328271b261b061b13281328271762143217160b382a3728132827142614251762173217160a276b362b16263526152605276215321502171203210 0 7 (178439126724297) box23817_6_gram43 box23817_6_gram46
private theorem box23817_6_gram42_checked : box23817_6_gram42.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram42_run box23817_6_gram42_left_eq box23817_6_gram42_right_eq box23817_6_gram43_checked box23817_6_gram46_checked

def box23817_6_gram40 : Tree 12 := .split 2 0x76217160 1 2 (68622284221904) box23817_6_gram41 box23817_6_gram42
private theorem box23817_6_gram40_checked : box23817_6_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram40_run box23817_6_gram40_left_eq box23817_6_gram40_right_eq box23817_6_gram41_checked box23817_6_gram42_checked

private def box23817_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram39_right.bind (run row23817Orientation.signs 32 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132813286718271b0614061762164b0b1607160631085b66175b263b063b382b5327532b1328132867182717621732171606175b963b263b3828132827176217160))).map Grid.toRows)
private def box23817_6_gram47_run0 : Option (Grid 12) := box23817_6_gram47_run0Rows.map Grid.ofRows
private theorem box23817_6_gram47_run0_eq : (box23817_6_gram39_right.bind (run row23817Orientation.signs 32 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132813286718271b0614061762164b0b1607160631085b66175b263b063b382b5327532b1328132867182717621732171606175b963b263b3828132827176217160)) = box23817_6_gram47_run0 := by decide +kernel

private def box23817_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram47_run0.bind (run row23817Orientation.signs 32 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132))).map Grid.toRows)
private def box23817_6_gram47_run32 : Option (Grid 12) := box23817_6_gram47_run32Rows.map Grid.ofRows
private theorem box23817_6_gram47_run32_eq : (box23817_6_gram47_run0.bind (run row23817Orientation.signs 32 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132)) = box23817_6_gram47_run32 := by decide +kernel

private def box23817_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram47_run32.bind (run row23817Orientation.signs 9 0x94a797a4746194b064b0976074a994a797a4))).map Grid.toRows)
private def box23817_6_gram47_run64 : Option (Grid 12) := box23817_6_gram47_run64Rows.map Grid.ofRows
private theorem box23817_6_gram47_run64_eq : (box23817_6_gram47_run32.bind (run row23817Orientation.signs 9 0x94a797a4746194b064b0976074a994a797a4)) = box23817_6_gram47_run64 := by decide +kernel

private theorem box23817_6_gram47_run : box23817_6_gram39_right.bind (run row23817Orientation.signs 73 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132813286718271b0614061762164b0b1607160631085b66175b263b063b382b5327532b1328132867182717621732171606175b963b263b3828132827176217160) = box23817_6_gram47_run64 :=
  run_from_eq row23817Orientation.signs 32 41 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132813286718271b0614061762164b0b1607160631085b66175b263b063b382b5327532b1328132867182717621732171606175b963b263b3828132827176217160 box23817_6_gram47_run0_eq (run_from_eq row23817Orientation.signs 32 9 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132 box23817_6_gram47_run32_eq (box23817_6_gram47_run64_eq))

def box23817_6_gram47 : Tree 12 := .close 73 0x94a797a4746194b064b0976074a994a797a490b3b953b38282717461b0614061762194b064b097607160b26590b3b9538253b382b362b532b13281328271b061406164b0631085b66175b2638253b382b132813286718271b0614061762164b0b1607160631085b66175b263b063b382b5327532b1328132867182717621732171606175b963b263b3828132827176217160
private theorem box23817_6_gram47_checked : box23817_6_gram47.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram47_run (by decide +kernel)

def box23817_6_gram39 : Tree 12 := .split 14 0x63526052762153215021716032102160712021536052502161203210 0 7 (187750729311879) box23817_6_gram40 box23817_6_gram47
private theorem box23817_6_gram39_checked : box23817_6_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram39_run box23817_6_gram39_left_eq box23817_6_gram39_right_eq box23817_6_gram40_checked box23817_6_gram47_checked

private def box23817_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram38_right.bind (run row23817Orientation.signs 8 0x54612130321061522130321021303210))).map Grid.toRows)
private def box23817_6_gram48_run0 : Option (Grid 12) := box23817_6_gram48_run0Rows.map Grid.ofRows
private theorem box23817_6_gram48_run0_eq : (box23817_6_gram38_right.bind (run row23817Orientation.signs 8 0x54612130321061522130321021303210)) = box23817_6_gram48_run0 := by decide +kernel

private theorem box23817_6_gram48_run : box23817_6_gram38_right.bind (run row23817Orientation.signs 8 0x54612130321061522130321021303210) = box23817_6_gram48_run0 :=
  box23817_6_gram48_run0_eq

private def box23817_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram48_run0 0 0 0 7 (187750729311879) false).map Grid.toRows)
private def box23817_6_gram48_left : Option (Grid 12) := box23817_6_gram48_leftRows.map Grid.ofRows
private theorem box23817_6_gram48_left_eq : splitChild? row23817Orientation.signs box23817_6_gram48_run0 0 0 0 7 (187750729311879) false = box23817_6_gram48_left := by decide +kernel

private def box23817_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram48_run0 0 0 0 7 (187750729311879) true).map Grid.toRows)
private def box23817_6_gram48_right : Option (Grid 12) := box23817_6_gram48_rightRows.map Grid.ofRows
private theorem box23817_6_gram48_right_eq : splitChild? row23817Orientation.signs box23817_6_gram48_run0 0 0 0 7 (187750729311879) true = box23817_6_gram48_right := by decide +kernel

private def box23817_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram48_left.bind (run row23817Orientation.signs 1 0x7320))).map Grid.toRows)
private def box23817_6_gram49_run0 : Option (Grid 12) := box23817_6_gram49_run0Rows.map Grid.ofRows
private theorem box23817_6_gram49_run0_eq : (box23817_6_gram48_left.bind (run row23817Orientation.signs 1 0x7320)) = box23817_6_gram49_run0 := by decide +kernel

private theorem box23817_6_gram49_run : box23817_6_gram48_left.bind (run row23817Orientation.signs 1 0x7320) = box23817_6_gram49_run0 :=
  box23817_6_gram49_run0_eq

private def box23817_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram49_run0 0 0 1 2 (91749213906128) false).map Grid.toRows)
private def box23817_6_gram49_left : Option (Grid 12) := box23817_6_gram49_leftRows.map Grid.ofRows
private theorem box23817_6_gram49_left_eq : splitChild? row23817Orientation.signs box23817_6_gram49_run0 0 0 1 2 (91749213906128) false = box23817_6_gram49_left := by decide +kernel

private def box23817_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram49_run0 0 0 1 2 (91749213906128) true).map Grid.toRows)
private def box23817_6_gram49_right : Option (Grid 12) := box23817_6_gram49_rightRows.map Grid.ofRows
private theorem box23817_6_gram49_right_eq : splitChild? row23817Orientation.signs box23817_6_gram49_run0 0 0 1 2 (91749213906128) true = box23817_6_gram49_right := by decide +kernel

private def box23817_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram49_left.bind (run row23817Orientation.signs 32 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261b061406164b0976073b8b083b382b732b13280328271b761b261b382b182b362b162b06263526152605281328271425140517621b32173215321502171203210))).map Grid.toRows)
private def box23817_6_gram50_run0 : Option (Grid 12) := box23817_6_gram50_run0Rows.map Grid.ofRows
private theorem box23817_6_gram50_run0_eq : (box23817_6_gram49_left.bind (run row23817Orientation.signs 32 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261b061406164b0976073b8b083b382b732b13280328271b761b261b382b182b362b162b06263526152605281328271425140517621b32173215321502171203210)) = box23817_6_gram50_run0 := by decide +kernel

private def box23817_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram50_run0.bind (run row23817Orientation.signs 32 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261))).map Grid.toRows)
private def box23817_6_gram50_run32 : Option (Grid 12) := box23817_6_gram50_run32Rows.map Grid.ofRows
private theorem box23817_6_gram50_run32_eq : (box23817_6_gram50_run0.bind (run row23817Orientation.signs 32 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261)) = box23817_6_gram50_run32 := by decide +kernel

private def box23817_6_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram50_run32.bind (run row23817Orientation.signs 19 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b7327461))).map Grid.toRows)
private def box23817_6_gram50_run64 : Option (Grid 12) := box23817_6_gram50_run64Rows.map Grid.ofRows
private theorem box23817_6_gram50_run64_eq : (box23817_6_gram50_run32.bind (run row23817Orientation.signs 19 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b7327461)) = box23817_6_gram50_run64 := by decide +kernel

private theorem box23817_6_gram50_run : box23817_6_gram49_left.bind (run row23817Orientation.signs 83 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261b061406164b0976073b8b083b382b732b13280328271b761b261b382b182b362b162b06263526152605281328271425140517621b32173215321502171203210) = box23817_6_gram50_run64 :=
  run_from_eq row23817Orientation.signs 32 51 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261b061406164b0976073b8b083b382b732b13280328271b761b261b382b182b362b162b06263526152605281328271425140517621b32173215321502171203210 box23817_6_gram50_run0_eq (run_from_eq row23817Orientation.signs 32 19 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261 box23817_6_gram50_run32_eq (box23817_6_gram50_run64_eq))

def box23817_6_gram50 : Tree 12 := .close 83 0xb43242714321427074a994a797a497537532746164b0946074a973b894a797a49753b73274614261b0614061b32194b064b073b894a797a4b9639753b382b7327532b1327461b261b0614061b32194b064b073b894a7b9639753b382b7327532b1327461b261b061406164b0976073b8b083b382b732b13280328271b761b261b382b182b362b162b06263526152605281328271425140517621b32173215321502171203210
private theorem box23817_6_gram50_checked : box23817_6_gram50.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram50_run (by decide +kernel)

private def box23817_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram49_right.bind (run row23817Orientation.signs 32 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b761746176217321532194b064b0b960b16021307120321094a7b083b9639753b382b362b162b062635261526052b3427532803282714261745142514051732153215021213071203210))).map Grid.toRows)
private def box23817_6_gram51_run0 : Option (Grid 12) := box23817_6_gram51_run0Rows.map Grid.ofRows
private theorem box23817_6_gram51_run0_eq : (box23817_6_gram49_right.bind (run row23817Orientation.signs 32 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b761746176217321532194b064b0b960b16021307120321094a7b083b9639753b382b362b162b062635261526052b3427532803282714261745142514051732153215021213071203210)) = box23817_6_gram51_run0 := by decide +kernel

private def box23817_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram51_run0.bind (run row23817Orientation.signs 19 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b7617461762173215321))).map Grid.toRows)
private def box23817_6_gram51_run32 : Option (Grid 12) := box23817_6_gram51_run32Rows.map Grid.ofRows
private theorem box23817_6_gram51_run32_eq : (box23817_6_gram51_run0.bind (run row23817Orientation.signs 19 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b7617461762173215321)) = box23817_6_gram51_run32 := by decide +kernel

private theorem box23817_6_gram51_run : box23817_6_gram49_right.bind (run row23817Orientation.signs 51 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b761746176217321532194b064b0b960b16021307120321094a7b083b9639753b382b362b162b062635261526052b3427532803282714261745142514051732153215021213071203210) = box23817_6_gram51_run32 :=
  run_from_eq row23817Orientation.signs 32 19 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b761746176217321532194b064b0b960b16021307120321094a7b083b9639753b382b362b162b062635261526052b3427532803282714261745142514051732153215021213071203210 box23817_6_gram51_run0_eq (box23817_6_gram51_run32_eq)

def box23817_6_gram51 : Tree 12 := .close 51 0x74a997b894a797a4b96398639753b3826352b73286b1b78186718271b761746176217321532194b064b0b960b16021307120321094a7b083b9639753b382b362b162b062635261526052b3427532803282714261745142514051732153215021213071203210
private theorem box23817_6_gram51_checked : box23817_6_gram51.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram51_run (by decide +kernel)

def box23817_6_gram49 : Tree 12 := .split 1 0x7320 1 2 (91749213906128) box23817_6_gram50 box23817_6_gram51
private theorem box23817_6_gram49_checked : box23817_6_gram49.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram49_run box23817_6_gram49_left_eq box23817_6_gram49_right_eq box23817_6_gram50_checked box23817_6_gram51_checked

private def box23817_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram48_right.bind (run row23817Orientation.signs 1 0x7320))).map Grid.toRows)
private def box23817_6_gram52_run0 : Option (Grid 12) := box23817_6_gram52_run0Rows.map Grid.ofRows
private theorem box23817_6_gram52_run0_eq : (box23817_6_gram48_right.bind (run row23817Orientation.signs 1 0x7320)) = box23817_6_gram52_run0 := by decide +kernel

private theorem box23817_6_gram52_run : box23817_6_gram48_right.bind (run row23817Orientation.signs 1 0x7320) = box23817_6_gram52_run0 :=
  box23817_6_gram52_run0_eq

private def box23817_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram52_run0 0 0 1 2 (91749213906128) false).map Grid.toRows)
private def box23817_6_gram52_left : Option (Grid 12) := box23817_6_gram52_leftRows.map Grid.ofRows
private theorem box23817_6_gram52_left_eq : splitChild? row23817Orientation.signs box23817_6_gram52_run0 0 0 1 2 (91749213906128) false = box23817_6_gram52_left := by decide +kernel

private def box23817_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram52_run0 0 0 1 2 (91749213906128) true).map Grid.toRows)
private def box23817_6_gram52_right : Option (Grid 12) := box23817_6_gram52_rightRows.map Grid.ofRows
private theorem box23817_6_gram52_right_eq : splitChild? row23817Orientation.signs box23817_6_gram52_run0 0 0 1 2 (91749213906128) true = box23817_6_gram52_right := by decide +kernel

private def box23817_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram52_left.bind (run row23817Orientation.signs 23 0x21b3b283b382b18281328271b321716082b3b263b382b362b1626352615260528132827176215321502171203210))).map Grid.toRows)
private def box23817_6_gram53_run0 : Option (Grid 12) := box23817_6_gram53_run0Rows.map Grid.ofRows
private theorem box23817_6_gram53_run0_eq : (box23817_6_gram52_left.bind (run row23817Orientation.signs 23 0x21b3b283b382b18281328271b321716082b3b263b382b362b1626352615260528132827176215321502171203210)) = box23817_6_gram53_run0 := by decide +kernel

private theorem box23817_6_gram53_run : box23817_6_gram52_left.bind (run row23817Orientation.signs 23 0x21b3b283b382b18281328271b321716082b3b263b382b362b1626352615260528132827176215321502171203210) = box23817_6_gram53_run0 :=
  box23817_6_gram53_run0_eq

def box23817_6_gram53 : Tree 12 := .close 23 0x21b3b283b382b18281328271b321716082b3b263b382b362b1626352615260528132827176215321502171203210
private theorem box23817_6_gram53_checked : box23817_6_gram53.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram53_run (by decide +kernel)

private def box23817_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram52_right.bind (run row23817Orientation.signs 10 0x328782b3b382b362635282715321213071203210))).map Grid.toRows)
private def box23817_6_gram54_run0 : Option (Grid 12) := box23817_6_gram54_run0Rows.map Grid.ofRows
private theorem box23817_6_gram54_run0_eq : (box23817_6_gram52_right.bind (run row23817Orientation.signs 10 0x328782b3b382b362635282715321213071203210)) = box23817_6_gram54_run0 := by decide +kernel

private theorem box23817_6_gram54_run : box23817_6_gram52_right.bind (run row23817Orientation.signs 10 0x328782b3b382b362635282715321213071203210) = box23817_6_gram54_run0 :=
  box23817_6_gram54_run0_eq

def box23817_6_gram54 : Tree 12 := .close 10 0x328782b3b382b362635282715321213071203210
private theorem box23817_6_gram54_checked : box23817_6_gram54.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram54_run (by decide +kernel)

def box23817_6_gram52 : Tree 12 := .split 1 0x7320 1 2 (91749213906128) box23817_6_gram53 box23817_6_gram54
private theorem box23817_6_gram52_checked : box23817_6_gram52.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram52_run box23817_6_gram52_left_eq box23817_6_gram52_right_eq box23817_6_gram53_checked box23817_6_gram54_checked

def box23817_6_gram48 : Tree 12 := .split 8 0x54612130321061522130321021303210 0 7 (187750729311879) box23817_6_gram49 box23817_6_gram52
private theorem box23817_6_gram48_checked : box23817_6_gram48.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram48_run box23817_6_gram48_left_eq box23817_6_gram48_right_eq box23817_6_gram49_checked box23817_6_gram52_checked

def box23817_6_gram38 : Tree 12 := .split 0 0x0 1 2 (82171175363008) box23817_6_gram39 box23817_6_gram48
theorem box23817_6_gram38_checked : box23817_6_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram38_run box23817_6_gram38_left_eq box23817_6_gram38_right_eq box23817_6_gram39_checked box23817_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
