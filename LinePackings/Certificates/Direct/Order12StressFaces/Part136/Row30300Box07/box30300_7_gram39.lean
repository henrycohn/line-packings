module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_7_gram39_run : box30300_7_gram38_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram38_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram38_left

private def box30300_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram38_left 0 0 4 5 (102345187875803) false).map Grid.toRows)
private def box30300_7_gram39_left : Option (Grid 12) := box30300_7_gram39_leftRows.map Grid.ofRows
private theorem box30300_7_gram39_left_eq : splitChild? row30300Orientation.signs box30300_7_gram38_left 0 0 4 5 (102345187875803) false = box30300_7_gram39_left := by decide +kernel

private def box30300_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram38_left 0 0 4 5 (102345187875803) true).map Grid.toRows)
private def box30300_7_gram39_right : Option (Grid 12) := box30300_7_gram39_rightRows.map Grid.ofRows
private theorem box30300_7_gram39_right_eq : splitChild? row30300Orientation.signs box30300_7_gram38_left 0 0 4 5 (102345187875803) true = box30300_7_gram39_right := by decide +kernel

private def box30300_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram39_left.bind (run row30300Orientation.signs 21 0xa954a9425320312053a8216561949654a2549254a361965150213120a68542652165b194856491546154))).map Grid.toRows)
private def box30300_7_gram40_run0 : Option (Grid 12) := box30300_7_gram40_run0Rows.map Grid.ofRows
private theorem box30300_7_gram40_run0_eq : (box30300_7_gram39_left.bind (run row30300Orientation.signs 21 0xa954a9425320312053a8216561949654a2549254a361965150213120a68542652165b194856491546154)) = box30300_7_gram40_run0 := by decide +kernel

private theorem box30300_7_gram40_run : box30300_7_gram39_left.bind (run row30300Orientation.signs 21 0xa954a9425320312053a8216561949654a2549254a361965150213120a68542652165b194856491546154) = box30300_7_gram40_run0 :=
  box30300_7_gram40_run0_eq

private def box30300_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram40_run0 0 0 5 6 (74159654773980) false).map Grid.toRows)
private def box30300_7_gram40_left : Option (Grid 12) := box30300_7_gram40_leftRows.map Grid.ofRows
private theorem box30300_7_gram40_left_eq : splitChild? row30300Orientation.signs box30300_7_gram40_run0 0 0 5 6 (74159654773980) false = box30300_7_gram40_left := by decide +kernel

private def box30300_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram40_run0 0 0 5 6 (74159654773980) true).map Grid.toRows)
private def box30300_7_gram40_right : Option (Grid 12) := box30300_7_gram40_rightRows.map Grid.ofRows
private theorem box30300_7_gram40_right_eq : splitChild? row30300Orientation.signs box30300_7_gram40_run0 0 0 5 6 (74159654773980) true = box30300_7_gram40_right := by decide +kernel

private def box30300_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram40_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b196a195a685b16531652165619485649654))).map Grid.toRows)
private def box30300_7_gram41_run0 : Option (Grid 12) := box30300_7_gram41_run0Rows.map Grid.ofRows
private theorem box30300_7_gram41_run0_eq : (box30300_7_gram40_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b196a195a685b16531652165619485649654)) = box30300_7_gram41_run0 := by decide +kernel

private theorem box30300_7_gram41_run : box30300_7_gram40_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b196a195a685b16531652165619485649654) = box30300_7_gram41_run0 :=
  box30300_7_gram41_run0_eq

def box30300_7_gram41 : Tree 12 := .close 14 0xa3b7ba61b361a3613120b196a195a685b16531652165619485649654
private theorem box30300_7_gram41_checked : box30300_7_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram41_run (by decide +kernel)

private def box30300_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram40_right.bind (run row30300Orientation.signs 27 0xa453a342a4325386438663854365a26543825362635232104365316553623120321053a8a6858265426531652165619485649654a361))).map Grid.toRows)
private def box30300_7_gram42_run0 : Option (Grid 12) := box30300_7_gram42_run0Rows.map Grid.ofRows
private theorem box30300_7_gram42_run0_eq : (box30300_7_gram40_right.bind (run row30300Orientation.signs 27 0xa453a342a4325386438663854365a26543825362635232104365316553623120321053a8a6858265426531652165619485649654a361)) = box30300_7_gram42_run0 := by decide +kernel

private theorem box30300_7_gram42_run : box30300_7_gram40_right.bind (run row30300Orientation.signs 27 0xa453a342a4325386438663854365a26543825362635232104365316553623120321053a8a6858265426531652165619485649654a361) = box30300_7_gram42_run0 :=
  box30300_7_gram42_run0_eq

def box30300_7_gram42 : Tree 12 := .close 27 0xa453a342a4325386438663854365a26543825362635232104365316553623120321053a8a6858265426531652165619485649654a361
private theorem box30300_7_gram42_checked : box30300_7_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram42_run (by decide +kernel)

def box30300_7_gram40 : Tree 12 := .split 21 0xa954a9425320312053a8216561949654a2549254a361965150213120a68542652165b194856491546154 5 6 (74159654773980) box30300_7_gram41 box30300_7_gram42
private theorem box30300_7_gram40_checked : box30300_7_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram40_run box30300_7_gram40_left_eq box30300_7_gram40_right_eq box30300_7_gram41_checked box30300_7_gram42_checked

private def box30300_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram39_right.bind (run row30300Orientation.signs 12 0xa361a6b1b1945320312074a5b4652165a254915461545041))).map Grid.toRows)
private def box30300_7_gram43_run0 : Option (Grid 12) := box30300_7_gram43_run0Rows.map Grid.ofRows
private theorem box30300_7_gram43_run0_eq : (box30300_7_gram39_right.bind (run row30300Orientation.signs 12 0xa361a6b1b1945320312074a5b4652165a254915461545041)) = box30300_7_gram43_run0 := by decide +kernel

private theorem box30300_7_gram43_run : box30300_7_gram39_right.bind (run row30300Orientation.signs 12 0xa361a6b1b1945320312074a5b4652165a254915461545041) = box30300_7_gram43_run0 :=
  box30300_7_gram43_run0_eq

private def box30300_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram43_run0 0 0 5 6 (74159654773980) false).map Grid.toRows)
private def box30300_7_gram43_left : Option (Grid 12) := box30300_7_gram43_leftRows.map Grid.ofRows
private theorem box30300_7_gram43_left_eq : splitChild? row30300Orientation.signs box30300_7_gram43_run0 0 0 5 6 (74159654773980) false = box30300_7_gram43_left := by decide +kernel

private def box30300_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram43_run0 0 0 5 6 (74159654773980) true).map Grid.toRows)
private def box30300_7_gram43_right : Option (Grid 12) := box30300_7_gram43_rightRows.map Grid.ofRows
private theorem box30300_7_gram43_right_eq : splitChild? row30300Orientation.signs box30300_7_gram43_run0 0 0 5 6 (74159654773980) true = box30300_7_gram43_right := by decide +kernel

private def box30300_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram43_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a772b697b5b385a3654365b265a265316572a49254ba61536153203120321093b853a8b598b298a685746582654265816531652165619498648564965453629651))).map Grid.toRows)
private def box30300_7_gram44_run0 : Option (Grid 12) := box30300_7_gram44_run0Rows.map Grid.ofRows
private theorem box30300_7_gram44_run0_eq : (box30300_7_gram43_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a772b697b5b385a3654365b265a265316572a49254ba61536153203120321093b853a8b598b298a685746582654265816531652165619498648564965453629651)) = box30300_7_gram44_run0 := by decide +kernel

private def box30300_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram44_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a7))).map Grid.toRows)
private def box30300_7_gram44_run32 : Option (Grid 12) := box30300_7_gram44_run32Rows.map Grid.ofRows
private theorem box30300_7_gram44_run32_eq : (box30300_7_gram44_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a7)) = box30300_7_gram44_run32 := by decide +kernel

private def box30300_7_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram44_run32.bind (run row30300Orientation.signs 7 0x32103298319893b7b3a797a5a395))).map Grid.toRows)
private def box30300_7_gram44_run64 : Option (Grid 12) := box30300_7_gram44_run64Rows.map Grid.ofRows
private theorem box30300_7_gram44_run64_eq : (box30300_7_gram44_run32.bind (run row30300Orientation.signs 7 0x32103298319893b7b3a797a5a395)) = box30300_7_gram44_run64 := by decide +kernel

private theorem box30300_7_gram44_run : box30300_7_gram43_left.bind (run row30300Orientation.signs 71 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a772b697b5b385a3654365b265a265316572a49254ba61536153203120321093b853a8b598b298a685746582654265816531652165619498648564965453629651) = box30300_7_gram44_run64 :=
  run_from_eq row30300Orientation.signs 32 39 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a772b697b5b385a3654365b265a265316572a49254ba61536153203120321093b853a8b598b298a685746582654265816531652165619498648564965453629651 box30300_7_gram44_run0_eq (run_from_eq row30300Orientation.signs 32 7 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a7 box30300_7_gram44_run32_eq (box30300_7_gram44_run64_eq))

def box30300_7_gram44 : Tree 12 := .close 71 0x32103298319893b7b3a797a5a395a985b36582656384815485937583ba73439243825362a3619361321087b963985398319893b7b3a7a195b385a365a954a942973293615361321053a893b7b3a772b697b5b385a3654365b265a265316572a49254ba61536153203120321093b853a8b598b298a685746582654265816531652165619498648564965453629651
private theorem box30300_7_gram44_checked : box30300_7_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram44_run (by decide +kernel)

private def box30300_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram43_right.bind (run row30300Orientation.signs 17 0xa3615398a6b1ba61936193b8a265b194b36196513120b46574652165a65496546154))).map Grid.toRows)
private def box30300_7_gram45_run0 : Option (Grid 12) := box30300_7_gram45_run0Rows.map Grid.ofRows
private theorem box30300_7_gram45_run0_eq : (box30300_7_gram43_right.bind (run row30300Orientation.signs 17 0xa3615398a6b1ba61936193b8a265b194b36196513120b46574652165a65496546154)) = box30300_7_gram45_run0 := by decide +kernel

private theorem box30300_7_gram45_run : box30300_7_gram43_right.bind (run row30300Orientation.signs 17 0xa3615398a6b1ba61936193b8a265b194b36196513120b46574652165a65496546154) = box30300_7_gram45_run0 :=
  box30300_7_gram45_run0_eq

private def box30300_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram45_run0 0 0 4 5 (108145086904590) false).map Grid.toRows)
private def box30300_7_gram45_left : Option (Grid 12) := box30300_7_gram45_leftRows.map Grid.ofRows
private theorem box30300_7_gram45_left_eq : splitChild? row30300Orientation.signs box30300_7_gram45_run0 0 0 4 5 (108145086904590) false = box30300_7_gram45_left := by decide +kernel

private def box30300_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram45_run0 0 0 4 5 (108145086904590) true).map Grid.toRows)
private def box30300_7_gram45_right : Option (Grid 12) := box30300_7_gram45_rightRows.map Grid.ofRows
private theorem box30300_7_gram45_right_eq : splitChild? row30300Orientation.signs box30300_7_gram45_run0 0 0 4 5 (108145086904590) true = box30300_7_gram45_right := by decide +kernel

private def box30300_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram45_left.bind (run row30300Orientation.signs 32 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b571a5a195a985b385a36572a4b294b1942194a954925481547063605253615021312075ba53a8b598b496a986a685826542658165216561949864856496549154))).map Grid.toRows)
private def box30300_7_gram46_run0 : Option (Grid 12) := box30300_7_gram46_run0Rows.map Grid.ofRows
private theorem box30300_7_gram46_run0_eq : (box30300_7_gram45_left.bind (run row30300Orientation.signs 32 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b571a5a195a985b385a36572a4b294b1942194a954925481547063605253615021312075ba53a8b598b496a986a685826542658165216561949864856496549154)) = box30300_7_gram46_run0 := by decide +kernel

private def box30300_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram46_run0.bind (run row30300Orientation.signs 25 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b5))).map Grid.toRows)
private def box30300_7_gram46_run32 : Option (Grid 12) := box30300_7_gram46_run32Rows.map Grid.ofRows
private theorem box30300_7_gram46_run32_eq : (box30300_7_gram46_run0.bind (run row30300Orientation.signs 25 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b5)) = box30300_7_gram46_run32 := by decide +kernel

private theorem box30300_7_gram46_run : box30300_7_gram45_left.bind (run row30300Orientation.signs 57 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b571a5a195a985b385a36572a4b294b1942194a954925481547063605253615021312075ba53a8b598b496a986a685826542658165216561949864856496549154) = box30300_7_gram46_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b571a5a195a985b385a36572a4b294b1942194a954925481547063605253615021312075ba53a8b598b496a986a685826542658165216561949864856496549154 box30300_7_gram46_run0_eq (box30300_7_gram46_run32_eq)

def box30300_7_gram46 : Tree 12 := .close 57 0x71b6719697a575b37693a973716393825362973276b176a1b361a361936171303120321063a83298319893b7b3a772b697b571a5a195a985b385a36572a4b294b1942194a954925481547063605253615021312075ba53a8b598b496a986a685826542658165216561949864856496549154
private theorem box30300_7_gram46_checked : box30300_7_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram46_run (by decide +kernel)

private def box30300_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram45_right.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a421948164a95492548154a9425342a6b1a3615361312075bab598b29874a5a195819574658265426531652165b194619498648564a6549654a2549154a94253424251))).map Grid.toRows)
private def box30300_7_gram47_run0 : Option (Grid 12) := box30300_7_gram47_run0Rows.map Grid.ofRows
private theorem box30300_7_gram47_run0_eq : (box30300_7_gram45_right.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a421948164a95492548154a9425342a6b1a3615361312075bab598b29874a5a195819574658265426531652165b194619498648564a6549654a2549154a94253424251)) = box30300_7_gram47_run0 := by decide +kernel

private def box30300_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram47_run0.bind (run row30300Orientation.signs 23 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a42194))).map Grid.toRows)
private def box30300_7_gram47_run32 : Option (Grid 12) := box30300_7_gram47_run32Rows.map Grid.ofRows
private theorem box30300_7_gram47_run32_eq : (box30300_7_gram47_run0.bind (run row30300Orientation.signs 23 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a42194)) = box30300_7_gram47_run32 := by decide +kernel

private theorem box30300_7_gram47_run : box30300_7_gram45_right.bind (run row30300Orientation.signs 55 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a421948164a95492548154a9425342a6b1a3615361312075bab598b29874a5a195819574658265426531652165b194619498648564a6549654a2549154a94253424251) = box30300_7_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a421948164a95492548154a9425342a6b1a3615361312075bab598b29874a5a195819574658265426531652165b194619498648564a6549654a2549154a94253424251 box30300_7_gram47_run0_eq (box30300_7_gram47_run32_eq)

def box30300_7_gram47 : Tree 12 := .close 55 0x31203298319893b7b3a7b3859732a36193615361321063a893b7b3a772b697b5a195b385b265316575a472a421948164a95492548154a9425342a6b1a3615361312075bab598b29874a5a195819574658265426531652165b194619498648564a6549654a2549154a94253424251
private theorem box30300_7_gram47_checked : box30300_7_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram47_run (by decide +kernel)

def box30300_7_gram45 : Tree 12 := .split 17 0xa3615398a6b1ba61936193b8a265b194b36196513120b46574652165a65496546154 4 5 (108145086904590) box30300_7_gram46 box30300_7_gram47
private theorem box30300_7_gram45_checked : box30300_7_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram45_run box30300_7_gram45_left_eq box30300_7_gram45_right_eq box30300_7_gram46_checked box30300_7_gram47_checked

def box30300_7_gram43 : Tree 12 := .split 12 0xa361a6b1b1945320312074a5b4652165a254915461545041 5 6 (74159654773980) box30300_7_gram44 box30300_7_gram45
private theorem box30300_7_gram43_checked : box30300_7_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram43_run box30300_7_gram43_left_eq box30300_7_gram43_right_eq box30300_7_gram44_checked box30300_7_gram45_checked

def box30300_7_gram39 : Tree 12 := .split 0 0x0 4 5 (102345187875803) box30300_7_gram40 box30300_7_gram43
theorem box30300_7_gram39_checked : box30300_7_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram39_run box30300_7_gram39_left_eq box30300_7_gram39_right_eq box30300_7_gram40_checked box30300_7_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
