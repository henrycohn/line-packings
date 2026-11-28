module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

/-! # Gram checks for row 27928 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_5_gram14_run0 : Option (Grid 12) := box27928_5_gram14_run0Rows.map Grid.ofRows
private theorem box27928_5_gram14_run0_eq : (box27928_5_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_5_gram14_run0 := by decide +kernel

private theorem box27928_5_gram14_run : box27928_5_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_5_gram14_run0 :=
  box27928_5_gram14_run0_eq

private def box27928_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram14_run0 0 0 1 6 (54131659971834) false).map Grid.toRows)
private def box27928_5_gram14_left : Option (Grid 12) := box27928_5_gram14_leftRows.map Grid.ofRows
private theorem box27928_5_gram14_left_eq : splitChild? row27928Orientation.signs box27928_5_gram14_run0 0 0 1 6 (54131659971834) false = box27928_5_gram14_left := by decide +kernel

private def box27928_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram14_run0 0 0 1 6 (54131659971834) true).map Grid.toRows)
private def box27928_5_gram14_right : Option (Grid 12) := box27928_5_gram14_rightRows.map Grid.ofRows
private theorem box27928_5_gram14_right_eq : splitChild? row27928Orientation.signs box27928_5_gram14_run0 0 0 1 6 (54131659971834) true = box27928_5_gram14_right := by decide +kernel

private def box27928_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram14_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_5_gram15_run0 : Option (Grid 12) := box27928_5_gram15_run0Rows.map Grid.ofRows
private theorem box27928_5_gram15_run0_eq : (box27928_5_gram14_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_5_gram15_run0 := by decide +kernel

private theorem box27928_5_gram15_run : box27928_5_gram14_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_5_gram15_run0 :=
  box27928_5_gram15_run0_eq

private def box27928_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram15_run0 0 0 1 9 (91944236588365) false).map Grid.toRows)
private def box27928_5_gram15_left : Option (Grid 12) := box27928_5_gram15_leftRows.map Grid.ofRows
private theorem box27928_5_gram15_left_eq : splitChild? row27928Orientation.signs box27928_5_gram15_run0 0 0 1 9 (91944236588365) false = box27928_5_gram15_left := by decide +kernel

private def box27928_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram15_run0 0 0 1 9 (91944236588365) true).map Grid.toRows)
private def box27928_5_gram15_right : Option (Grid 12) := box27928_5_gram15_rightRows.map Grid.ofRows
private theorem box27928_5_gram15_right_eq : splitChild? row27928Orientation.signs box27928_5_gram15_run0 0 0 1 9 (91944236588365) true = box27928_5_gram15_right := by decide +kernel

private def box27928_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram15_left.bind (run row27928Orientation.signs 20 0x409194a084934391409194a0321094a18691a0918091a08185312190a196a0968193b08380919031))).map Grid.toRows)
private def box27928_5_gram16_run0 : Option (Grid 12) := box27928_5_gram16_run0Rows.map Grid.ofRows
private theorem box27928_5_gram16_run0_eq : (box27928_5_gram15_left.bind (run row27928Orientation.signs 20 0x409194a084934391409194a0321094a18691a0918091a08185312190a196a0968193b08380919031)) = box27928_5_gram16_run0 := by decide +kernel

private theorem box27928_5_gram16_run : box27928_5_gram15_left.bind (run row27928Orientation.signs 20 0x409194a084934391409194a0321094a18691a0918091a08185312190a196a0968193b08380919031) = box27928_5_gram16_run0 :=
  box27928_5_gram16_run0_eq

private def box27928_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram16_run0 0 0 1 6 (36557607104760) false).map Grid.toRows)
private def box27928_5_gram16_left : Option (Grid 12) := box27928_5_gram16_leftRows.map Grid.ofRows
private theorem box27928_5_gram16_left_eq : splitChild? row27928Orientation.signs box27928_5_gram16_run0 0 0 1 6 (36557607104760) false = box27928_5_gram16_left := by decide +kernel

private def box27928_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram16_run0 0 0 1 6 (36557607104760) true).map Grid.toRows)
private def box27928_5_gram16_right : Option (Grid 12) := box27928_5_gram16_rightRows.map Grid.ofRows
private theorem box27928_5_gram16_right_eq : splitChild? row27928Orientation.signs box27928_5_gram16_run0 0 0 1 6 (36557607104760) true = box27928_5_gram16_right := by decide +kernel

private def box27928_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram16_left.bind (run row27928Orientation.signs 32 0x942042b7b486b6958693b983b28395638472849164914291409195615361926182613261635194a02190951063b8b398b986b68586936193b653a06286916391a2918561536192615061635160316021))).map Grid.toRows)
private def box27928_5_gram17_run0 : Option (Grid 12) := box27928_5_gram17_run0Rows.map Grid.ofRows
private theorem box27928_5_gram17_run0_eq : (box27928_5_gram16_left.bind (run row27928Orientation.signs 32 0x942042b7b486b6958693b983b28395638472849164914291409195615361926182613261635194a02190951063b8b398b986b68586936193b653a06286916391a2918561536192615061635160316021)) = box27928_5_gram17_run0 := by decide +kernel

private def box27928_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram17_run0.bind (run row27928Orientation.signs 8 0x942042b7b486b6958693b983b2839563))).map Grid.toRows)
private def box27928_5_gram17_run32 : Option (Grid 12) := box27928_5_gram17_run32Rows.map Grid.ofRows
private theorem box27928_5_gram17_run32_eq : (box27928_5_gram17_run0.bind (run row27928Orientation.signs 8 0x942042b7b486b6958693b983b2839563)) = box27928_5_gram17_run32 := by decide +kernel

private theorem box27928_5_gram17_run : box27928_5_gram16_left.bind (run row27928Orientation.signs 40 0x942042b7b486b6958693b983b28395638472849164914291409195615361926182613261635194a02190951063b8b398b986b68586936193b653a06286916391a2918561536192615061635160316021) = box27928_5_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x942042b7b486b6958693b983b28395638472849164914291409195615361926182613261635194a02190951063b8b398b986b68586936193b653a06286916391a2918561536192615061635160316021 box27928_5_gram17_run0_eq (box27928_5_gram17_run32_eq)

def box27928_5_gram17 : Tree 12 := .close 40 0x942042b7b486b6958693b983b28395638472849164914291409195615361926182613261635194a02190951063b8b398b986b68586936193b653a06286916391a2918561536192615061635160316021
private theorem box27928_5_gram17_checked : box27928_5_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram17_run (by decide +kernel)

private def box27928_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram16_right.bind (run row27928Orientation.signs 32 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740b182a0624091b251b0519741602194a02190a296b2837382b18271827082a062a2913291a091926182615061b251603160212190a16286916391a29192615261))).map Grid.toRows)
private def box27928_5_gram18_run0 : Option (Grid 12) := box27928_5_gram18_run0Rows.map Grid.ofRows
private theorem box27928_5_gram18_run0_eq : (box27928_5_gram16_right.bind (run row27928Orientation.signs 32 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740b182a0624091b251b0519741602194a02190a296b2837382b18271827082a062a2913291a091926182615061b251603160212190a16286916391a29192615261)) = box27928_5_gram18_run0 := by decide +kernel

private def box27928_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram18_run0.bind (run row27928Orientation.signs 29 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740))).map Grid.toRows)
private def box27928_5_gram18_run32 : Option (Grid 12) := box27928_5_gram18_run32Rows.map Grid.ofRows
private theorem box27928_5_gram18_run32_eq : (box27928_5_gram18_run0.bind (run row27928Orientation.signs 29 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740)) = box27928_5_gram18_run32 := by decide +kernel

private theorem box27928_5_gram18_run : box27928_5_gram16_right.bind (run row27928Orientation.signs 61 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740b182a0624091b251b0519741602194a02190a296b2837382b18271827082a062a2913291a091926182615061b251603160212190a16286916391a29192615261) = box27928_5_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 29 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740b182a0624091b251b0519741602194a02190a296b2837382b18271827082a062a2913291a091926182615061b251603160212190a16286916391a29192615261 box27928_5_gram18_run0_eq (box27928_5_gram18_run32_eq)

def box27928_5_gram18 : Tree 12 := .close 61 0x82748472874284918790429097b884b742b7b983b2838732b4903210b3987364b98376426491439142913291b381b05194a073904290b9409740b182a0624091b251b0519741602194a02190a296b2837382b18271827082a062a2913291a091926182615061b251603160212190a16286916391a29192615261
private theorem box27928_5_gram18_checked : box27928_5_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram18_run (by decide +kernel)

def box27928_5_gram16 : Tree 12 := .split 20 0x409194a084934391409194a0321094a18691a0918091a08185312190a196a0968193b08380919031 1 6 (36557607104760) box27928_5_gram17 box27928_5_gram18
private theorem box27928_5_gram16_checked : box27928_5_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram16_run box27928_5_gram16_left_eq box27928_5_gram16_right_eq box27928_5_gram17_checked box27928_5_gram18_checked

private def box27928_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram15_right.bind (run row27928Orientation.signs 32 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a062329121303210a29684936092b1824391829132914091b2519231602194a021303210a0628691a2913291a091a081526121303210a196a096819332918091903160212190))).map Grid.toRows)
private def box27928_5_gram19_run0 : Option (Grid 12) := box27928_5_gram19_run0Rows.map Grid.ofRows
private theorem box27928_5_gram19_run0_eq : (box27928_5_gram15_right.bind (run row27928Orientation.signs 32 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a062329121303210a29684936092b1824391829132914091b2519231602194a021303210a0628691a2913291a091a081526121303210a196a096819332918091903160212190)) = box27928_5_gram19_run0 := by decide +kernel

private def box27928_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram19_run0.bind (run row27928Orientation.signs 32 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a06232912130))).map Grid.toRows)
private def box27928_5_gram19_run32 : Option (Grid 12) := box27928_5_gram19_run32Rows.map Grid.ofRows
private theorem box27928_5_gram19_run32_eq : (box27928_5_gram19_run0.bind (run row27928Orientation.signs 32 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a06232912130)) = box27928_5_gram19_run32 := by decide +kernel

private def box27928_5_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram19_run32.bind (run row27928Orientation.signs 26 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761))).map Grid.toRows)
private def box27928_5_gram19_run64 : Option (Grid 12) := box27928_5_gram19_run64Rows.map Grid.ofRows
private theorem box27928_5_gram19_run64_eq : (box27928_5_gram19_run32.bind (run row27928Orientation.signs 26 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761)) = box27928_5_gram19_run64 := by decide +kernel

private theorem box27928_5_gram19_run : box27928_5_gram15_right.bind (run row27928Orientation.signs 90 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a062329121303210a29684936092b1824391829132914091b2519231602194a021303210a0628691a2913291a091a081526121303210a196a096819332918091903160212190) = box27928_5_gram19_run64 :=
  run_from_eq row27928Orientation.signs 32 58 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a062329121303210a29684936092b1824391829132914091b2519231602194a021303210a0628691a2913291a091a081526121303210a196a096819332918091903160212190 box27928_5_gram19_run0_eq (run_from_eq row27928Orientation.signs 32 26 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a06232912130 box27928_5_gram19_run32_eq (box27928_5_gram19_run64_eq))

def box27928_5_gram19 : Tree 12 := .close 90 0x42878274849142919481872194a084b771a4a162a0624091a7819481b4515431872184b7a29671a46092b18243918291a7818761b451b251543192317621602194a02130321071a4b182a762a162a062764264914391829142913291429021303210a296b251923194a021303210a062329121303210a29684936092b1824391829132914091b2519231602194a021303210a0628691a2913291a091a081526121303210a196a096819332918091903160212190
private theorem box27928_5_gram19_checked : box27928_5_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram19_run (by decide +kernel)

def box27928_5_gram15 : Tree 12 := .split 1 0x6031 1 9 (91944236588365) box27928_5_gram16 box27928_5_gram19
private theorem box27928_5_gram15_checked : box27928_5_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram15_run box27928_5_gram15_left_eq box27928_5_gram15_right_eq box27928_5_gram16_checked box27928_5_gram19_checked

private def box27928_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram14_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_5_gram20_run0 : Option (Grid 12) := box27928_5_gram20_run0Rows.map Grid.ofRows
private theorem box27928_5_gram20_run0_eq : (box27928_5_gram14_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_5_gram20_run0 := by decide +kernel

private theorem box27928_5_gram20_run : box27928_5_gram14_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_5_gram20_run0 :=
  box27928_5_gram20_run0_eq

private def box27928_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram20_run0 0 0 1 9 (91944236588365) false).map Grid.toRows)
private def box27928_5_gram20_left : Option (Grid 12) := box27928_5_gram20_leftRows.map Grid.ofRows
private theorem box27928_5_gram20_left_eq : splitChild? row27928Orientation.signs box27928_5_gram20_run0 0 0 1 9 (91944236588365) false = box27928_5_gram20_left := by decide +kernel

private def box27928_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram20_run0 0 0 1 9 (91944236588365) true).map Grid.toRows)
private def box27928_5_gram20_right : Option (Grid 12) := box27928_5_gram20_rightRows.map Grid.ofRows
private theorem box27928_5_gram20_right_eq : splitChild? row27928Orientation.signs box27928_5_gram20_run0 0 0 1 9 (91944236588365) true = box27928_5_gram20_right := by decide +kernel

private def box27928_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram20_left.bind (run row27928Orientation.signs 29 0x4091852194a02190a296849352634391829132914091926194a02190a0628691a0913210a296a1968193b083a062a29180916091926190312190))).map Grid.toRows)
private def box27928_5_gram21_run0 : Option (Grid 12) := box27928_5_gram21_run0Rows.map Grid.ofRows
private theorem box27928_5_gram21_run0_eq : (box27928_5_gram20_left.bind (run row27928Orientation.signs 29 0x4091852194a02190a296849352634391829132914091926194a02190a0628691a0913210a296a1968193b083a062a29180916091926190312190)) = box27928_5_gram21_run0 := by decide +kernel

private theorem box27928_5_gram21_run : box27928_5_gram20_left.bind (run row27928Orientation.signs 29 0x4091852194a02190a296849352634391829132914091926194a02190a0628691a0913210a296a1968193b083a062a29180916091926190312190) = box27928_5_gram21_run0 :=
  box27928_5_gram21_run0_eq

private def box27928_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram21_run0 0 0 1 6 (71705712838908) false).map Grid.toRows)
private def box27928_5_gram21_left : Option (Grid 12) := box27928_5_gram21_leftRows.map Grid.ofRows
private theorem box27928_5_gram21_left_eq : splitChild? row27928Orientation.signs box27928_5_gram21_run0 0 0 1 6 (71705712838908) false = box27928_5_gram21_left := by decide +kernel

private def box27928_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram21_run0 0 0 1 6 (71705712838908) true).map Grid.toRows)
private def box27928_5_gram21_right : Option (Grid 12) := box27928_5_gram21_rightRows.map Grid.ofRows
private theorem box27928_5_gram21_right_eq : splitChild? row27928Orientation.signs box27928_5_gram21_run0 0 0 1 6 (71705712838908) true = box27928_5_gram21_right := by decide +kernel

private def box27928_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram21_left.bind (run row27928Orientation.signs 32 0x82748472874287328491829142919481826194a0219084b742b7b283a0628732b4903210a2967364b98373927382764264914391829142913291b051974194a0b386b186b6857182a062869163918561436192618261506160318621))).map Grid.toRows)
private def box27928_5_gram22_run0 : Option (Grid 12) := box27928_5_gram22_run0Rows.map Grid.ofRows
private theorem box27928_5_gram22_run0_eq : (box27928_5_gram21_left.bind (run row27928Orientation.signs 32 0x82748472874287328491829142919481826194a0219084b742b7b283a0628732b4903210a2967364b98373927382764264914391829142913291b051974194a0b386b186b6857182a062869163918561436192618261506160318621)) = box27928_5_gram22_run0 := by decide +kernel

private def box27928_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram22_run0.bind (run row27928Orientation.signs 14 0x82748472874287328491829142919481826194a0219084b742b7b283))).map Grid.toRows)
private def box27928_5_gram22_run32 : Option (Grid 12) := box27928_5_gram22_run32Rows.map Grid.ofRows
private theorem box27928_5_gram22_run32_eq : (box27928_5_gram22_run0.bind (run row27928Orientation.signs 14 0x82748472874287328491829142919481826194a0219084b742b7b283)) = box27928_5_gram22_run32 := by decide +kernel

private theorem box27928_5_gram22_run : box27928_5_gram21_left.bind (run row27928Orientation.signs 46 0x82748472874287328491829142919481826194a0219084b742b7b283a0628732b4903210a2967364b98373927382764264914391829142913291b051974194a0b386b186b6857182a062869163918561436192618261506160318621) = box27928_5_gram22_run32 :=
  run_from_eq row27928Orientation.signs 32 14 0x82748472874287328491829142919481826194a0219084b742b7b283a0628732b4903210a2967364b98373927382764264914391829142913291b051974194a0b386b186b6857182a062869163918561436192618261506160318621 box27928_5_gram22_run0_eq (box27928_5_gram22_run32_eq)

def box27928_5_gram22 : Tree 12 := .close 46 0x82748472874287328491829142919481826194a0219084b742b7b283a0628732b4903210a2967364b98373927382764264914391829142913291b051974194a0b386b186b6857182a062869163918561436192618261506160318621
private theorem box27928_5_gram22_checked : box27928_5_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram22_run (by decide +kernel)

private def box27928_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram21_right.bind (run row27928Orientation.signs 20 0x42b7b463b653b25364914391532194a0429032102196b386b685a062869163918561526160318621))).map Grid.toRows)
private def box27928_5_gram23_run0 : Option (Grid 12) := box27928_5_gram23_run0Rows.map Grid.ofRows
private theorem box27928_5_gram23_run0_eq : (box27928_5_gram21_right.bind (run row27928Orientation.signs 20 0x42b7b463b653b25364914391532194a0429032102196b386b685a062869163918561526160318621)) = box27928_5_gram23_run0 := by decide +kernel

private theorem box27928_5_gram23_run : box27928_5_gram21_right.bind (run row27928Orientation.signs 20 0x42b7b463b653b25364914391532194a0429032102196b386b685a062869163918561526160318621) = box27928_5_gram23_run0 :=
  box27928_5_gram23_run0_eq

def box27928_5_gram23 : Tree 12 := .close 20 0x42b7b463b653b25364914391532194a0429032102196b386b685a062869163918561526160318621
private theorem box27928_5_gram23_checked : box27928_5_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram23_run (by decide +kernel)

def box27928_5_gram21 : Tree 12 := .split 29 0x4091852194a02190a296849352634391829132914091926194a02190a0628691a0913210a296a1968193b083a062a29180916091926190312190 1 6 (71705712838908) box27928_5_gram22 box27928_5_gram23
private theorem box27928_5_gram21_checked : box27928_5_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram21_run box27928_5_gram21_left_eq box27928_5_gram21_right_eq box27928_5_gram22_checked box27928_5_gram23_checked

private def box27928_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram20_right.bind (run row27928Orientation.signs 32 0x82712130719494729162829142913291978197619741872194a02130321071a481937182a762a1629162a0628291329140919261826194a021303210a29661926092a0628691329192612190a2968193a2919461926190312190))).map Grid.toRows)
private def box27928_5_gram24_run0 : Option (Grid 12) := box27928_5_gram24_run0Rows.map Grid.ofRows
private theorem box27928_5_gram24_run0_eq : (box27928_5_gram20_right.bind (run row27928Orientation.signs 32 0x82712130719494729162829142913291978197619741872194a02130321071a481937182a762a1629162a0628291329140919261826194a021303210a29661926092a0628691329192612190a2968193a2919461926190312190)) = box27928_5_gram24_run0 := by decide +kernel

private def box27928_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram24_run0.bind (run row27928Orientation.signs 13 0x82712130719494729162829142913291978197619741872194a0))).map Grid.toRows)
private def box27928_5_gram24_run32 : Option (Grid 12) := box27928_5_gram24_run32Rows.map Grid.ofRows
private theorem box27928_5_gram24_run32_eq : (box27928_5_gram24_run0.bind (run row27928Orientation.signs 13 0x82712130719494729162829142913291978197619741872194a0)) = box27928_5_gram24_run32 := by decide +kernel

private theorem box27928_5_gram24_run : box27928_5_gram20_right.bind (run row27928Orientation.signs 45 0x82712130719494729162829142913291978197619741872194a02130321071a481937182a762a1629162a0628291329140919261826194a021303210a29661926092a0628691329192612190a2968193a2919461926190312190) = box27928_5_gram24_run32 :=
  run_from_eq row27928Orientation.signs 32 13 0x82712130719494729162829142913291978197619741872194a02130321071a481937182a762a1629162a0628291329140919261826194a021303210a29661926092a0628691329192612190a2968193a2919461926190312190 box27928_5_gram24_run0_eq (box27928_5_gram24_run32_eq)

def box27928_5_gram24 : Tree 12 := .close 45 0x82712130719494729162829142913291978197619741872194a02130321071a481937182a762a1629162a0628291329140919261826194a021303210a29661926092a0628691329192612190a2968193a2919461926190312190
private theorem box27928_5_gram24_checked : box27928_5_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram24_run (by decide +kernel)

def box27928_5_gram20 : Tree 12 := .split 2 0xa1966031 1 9 (91944236588365) box27928_5_gram21 box27928_5_gram24
private theorem box27928_5_gram20_checked : box27928_5_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram20_run box27928_5_gram20_left_eq box27928_5_gram20_right_eq box27928_5_gram21_checked box27928_5_gram24_checked

def box27928_5_gram14 : Tree 12 := .split 1 0x9031 1 6 (54131659971834) box27928_5_gram15 box27928_5_gram20
theorem box27928_5_gram14_checked : box27928_5_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram14_run box27928_5_gram14_left_eq box27928_5_gram14_right_eq box27928_5_gram15_checked box27928_5_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
