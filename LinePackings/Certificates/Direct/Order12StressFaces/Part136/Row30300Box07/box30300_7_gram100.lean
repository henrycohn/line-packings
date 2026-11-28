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
private theorem box30300_7_gram100_run : box30300_7_gram90_right.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram90_right :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram90_right

private def box30300_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram90_right 0 0 4 5 (128961093759040) false).map Grid.toRows)
private def box30300_7_gram100_left : Option (Grid 12) := box30300_7_gram100_leftRows.map Grid.ofRows
private theorem box30300_7_gram100_left_eq : splitChild? row30300Orientation.signs box30300_7_gram90_right 0 0 4 5 (128961093759040) false = box30300_7_gram100_left := by decide +kernel

private def box30300_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram90_right 0 0 4 5 (128961093759040) true).map Grid.toRows)
private def box30300_7_gram100_right : Option (Grid 12) := box30300_7_gram100_rightRows.map Grid.ofRows
private theorem box30300_7_gram100_right_eq : splitChild? row30300Orientation.signs box30300_7_gram90_right 0 0 4 5 (128961093759040) true = box30300_7_gram100_right := by decide +kernel

private def box30300_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram100_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_7_gram101_run0 : Option (Grid 12) := box30300_7_gram101_run0Rows.map Grid.ofRows
private theorem box30300_7_gram101_run0_eq : (box30300_7_gram100_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_7_gram101_run0 := by decide +kernel

private theorem box30300_7_gram101_run : box30300_7_gram100_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_7_gram101_run0 :=
  box30300_7_gram101_run0_eq

private def box30300_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram101_run0 0 0 5 6 (63817169168995) false).map Grid.toRows)
private def box30300_7_gram101_left : Option (Grid 12) := box30300_7_gram101_leftRows.map Grid.ofRows
private theorem box30300_7_gram101_left_eq : splitChild? row30300Orientation.signs box30300_7_gram101_run0 0 0 5 6 (63817169168995) false = box30300_7_gram101_left := by decide +kernel

private def box30300_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram101_run0 0 0 5 6 (63817169168995) true).map Grid.toRows)
private def box30300_7_gram101_right : Option (Grid 12) := box30300_7_gram101_rightRows.map Grid.ofRows
private theorem box30300_7_gram101_right_eq : splitChild? row30300Orientation.signs box30300_7_gram101_run0 0 0 5 6 (63817169168995) true = box30300_7_gram101_right := by decide +kernel

private def box30300_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram101_left.bind (run row30300Orientation.signs 8 0x5320506193b861949654965161545362))).map Grid.toRows)
private def box30300_7_gram102_run0 : Option (Grid 12) := box30300_7_gram102_run0Rows.map Grid.ofRows
private theorem box30300_7_gram102_run0_eq : (box30300_7_gram101_left.bind (run row30300Orientation.signs 8 0x5320506193b861949654965161545362)) = box30300_7_gram102_run0 := by decide +kernel

private theorem box30300_7_gram102_run : box30300_7_gram101_left.bind (run row30300Orientation.signs 8 0x5320506193b861949654965161545362) = box30300_7_gram102_run0 :=
  box30300_7_gram102_run0_eq

private def box30300_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram102_run0 0 0 4 5 (121453039846209) false).map Grid.toRows)
private def box30300_7_gram102_left : Option (Grid 12) := box30300_7_gram102_leftRows.map Grid.ofRows
private theorem box30300_7_gram102_left_eq : splitChild? row30300Orientation.signs box30300_7_gram102_run0 0 0 4 5 (121453039846209) false = box30300_7_gram102_left := by decide +kernel

private def box30300_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram102_run0 0 0 4 5 (121453039846209) true).map Grid.toRows)
private def box30300_7_gram102_right : Option (Grid 12) := box30300_7_gram102_rightRows.map Grid.ofRows
private theorem box30300_7_gram102_right_eq : splitChild? row30300Orientation.signs box30300_7_gram102_run0 0 0 4 5 (121453039846209) true = box30300_7_gram102_right := by decide +kernel

private def box30300_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram102_left.bind (run row30300Orientation.signs 32 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7b3a772b697b5b3856385b86572a4b194219481644352a3615361925142513120b598b29874b674a5a685b4658265816531652165619421949864856496549154))).map Grid.toRows)
private def box30300_7_gram103_run0 : Option (Grid 12) := box30300_7_gram103_run0Rows.map Grid.ofRows
private theorem box30300_7_gram103_run0_eq : (box30300_7_gram102_left.bind (run row30300Orientation.signs 32 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7b3a772b697b5b3856385b86572a4b194219481644352a3615361925142513120b598b29874b674a5a685b4658265816531652165619421949864856496549154)) = box30300_7_gram103_run0 := by decide +kernel

private def box30300_7_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram103_run0.bind (run row30300Orientation.signs 24 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7))).map Grid.toRows)
private def box30300_7_gram103_run32 : Option (Grid 12) := box30300_7_gram103_run32Rows.map Grid.ofRows
private theorem box30300_7_gram103_run32_eq : (box30300_7_gram103_run0.bind (run row30300Orientation.signs 24 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7)) = box30300_7_gram103_run32 := by decide +kernel

private theorem box30300_7_gram103_run : box30300_7_gram102_left.bind (run row30300Orientation.signs 56 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7b3a772b697b5b3856385b86572a4b194219481644352a3615361925142513120b598b29874b674a5a685b4658265816531652165619421949864856496549154) = box30300_7_gram103_run32 :=
  run_from_eq row30300Orientation.signs 32 24 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7b3a772b697b5b3856385b86572a4b194219481644352a3615361925142513120b598b29874b674a5a685b4658265816531652165619421949864856496549154 box30300_7_gram103_run0_eq (box30300_7_gram103_run32_eq)

def box30300_7_gram103 : Tree 12 := .close 56 0x816381434392438263523152321063985398319893b7b3a7b385b865a3659732ba61936153619251321053a8b59893b7b3a772b697b5b3856385b86572a4b194219481644352a3615361925142513120b598b29874b674a5a685b4658265816531652165619421949864856496549154
private theorem box30300_7_gram103_checked : box30300_7_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram103_run (by decide +kernel)

private def box30300_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram102_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b772b642b697b5b385b865b465b365b265216572a4b1942194536175b9b598b298b496428674a5819574658265b16581653165619498648564a6549654a2549154))).map Grid.toRows)
private def box30300_7_gram104_run0 : Option (Grid 12) := box30300_7_gram104_run0Rows.map Grid.ofRows
private theorem box30300_7_gram104_run0_eq : (box30300_7_gram102_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b772b642b697b5b385b865b465b365b265216572a4b1942194536175b9b598b298b496428674a5819574658265b16581653165619498648564a6549654a2549154)) = box30300_7_gram104_run0 := by decide +kernel

private def box30300_7_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram104_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b7))).map Grid.toRows)
private def box30300_7_gram104_run32 : Option (Grid 12) := box30300_7_gram104_run32Rows.map Grid.ofRows
private theorem box30300_7_gram104_run32_eq : (box30300_7_gram104_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b7)) = box30300_7_gram104_run32 := by decide +kernel

private def box30300_7_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram104_run32.bind (run row30300Orientation.signs 3 0x321032983198))).map Grid.toRows)
private def box30300_7_gram104_run64 : Option (Grid 12) := box30300_7_gram104_run64Rows.map Grid.ofRows
private theorem box30300_7_gram104_run64_eq : (box30300_7_gram104_run32.bind (run row30300Orientation.signs 3 0x321032983198)) = box30300_7_gram104_run64 := by decide +kernel

private theorem box30300_7_gram104_run : box30300_7_gram102_right.bind (run row30300Orientation.signs 67 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b772b642b697b5b385b865b465b365b265216572a4b1942194536175b9b598b298b496428674a5819574658265b16581653165619498648564a6549654a2549154) = box30300_7_gram104_run64 :=
  run_from_eq row30300Orientation.signs 32 35 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b772b642b697b5b385b865b465b365b265216572a4b1942194536175b9b598b298b496428674a5819574658265b16581653165619498648564a6549654a2549154 box30300_7_gram104_run0_eq (run_from_eq row30300Orientation.signs 32 3 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b7 box30300_7_gram104_run32_eq (box30300_7_gram104_run64_eq))

def box30300_7_gram104 : Tree 12 := .close 67 0x32103298319893b7b37676b5b385638576549254758397325361321075ba87b974b9b5985398319893b763b7b3a7b385a36572a49732a6b1ba619361536192513120321093b772b642b697b5b385b865b465b365b265216572a4b1942194536175b9b598b298b496428674a5819574658265b16581653165619498648564a6549654a2549154
private theorem box30300_7_gram104_checked : box30300_7_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram104_run (by decide +kernel)

def box30300_7_gram102 : Tree 12 := .split 8 0x5320506193b861949654965161545362 4 5 (121453039846209) box30300_7_gram103 box30300_7_gram104
private theorem box30300_7_gram102_checked : box30300_7_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram101_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram102_run box30300_7_gram102_left_eq box30300_7_gram102_right_eq box30300_7_gram103_checked box30300_7_gram104_checked

private def box30300_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram101_right.bind (run row30300Orientation.signs 5 0x8165b46574658564a654))).map Grid.toRows)
private def box30300_7_gram105_run0 : Option (Grid 12) := box30300_7_gram105_run0Rows.map Grid.ofRows
private theorem box30300_7_gram105_run0_eq : (box30300_7_gram101_right.bind (run row30300Orientation.signs 5 0x8165b46574658564a654)) = box30300_7_gram105_run0 := by decide +kernel

private theorem box30300_7_gram105_run : box30300_7_gram101_right.bind (run row30300Orientation.signs 5 0x8165b46574658564a654) = box30300_7_gram105_run0 :=
  box30300_7_gram105_run0_eq

private def box30300_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram105_run0 0 0 4 5 (121453039846209) false).map Grid.toRows)
private def box30300_7_gram105_left : Option (Grid 12) := box30300_7_gram105_leftRows.map Grid.ofRows
private theorem box30300_7_gram105_left_eq : splitChild? row30300Orientation.signs box30300_7_gram105_run0 0 0 4 5 (121453039846209) false = box30300_7_gram105_left := by decide +kernel

private def box30300_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram105_run0 0 0 4 5 (121453039846209) true).map Grid.toRows)
private def box30300_7_gram105_right : Option (Grid 12) := box30300_7_gram105_rightRows.map Grid.ofRows
private theorem box30300_7_gram105_right_eq : splitChild? row30300Orientation.signs box30300_7_gram105_run0 0 0 4 5 (121453039846209) true = box30300_7_gram105_right := by decide +kernel

private def box30300_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram105_left.bind (run row30300Orientation.signs 23 0x9361531093b8b59872a49864a6b1ba61b3619651425150213120b29874a582652165b19421948564965491546154))).map Grid.toRows)
private def box30300_7_gram106_run0 : Option (Grid 12) := box30300_7_gram106_run0Rows.map Grid.ofRows
private theorem box30300_7_gram106_run0_eq : (box30300_7_gram105_left.bind (run row30300Orientation.signs 23 0x9361531093b8b59872a49864a6b1ba61b3619651425150213120b29874a582652165b19421948564965491546154)) = box30300_7_gram106_run0 := by decide +kernel

private theorem box30300_7_gram106_run : box30300_7_gram105_left.bind (run row30300Orientation.signs 23 0x9361531093b8b59872a49864a6b1ba61b3619651425150213120b29874a582652165b19421948564965491546154) = box30300_7_gram106_run0 :=
  box30300_7_gram106_run0_eq

private def box30300_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram106_run0 0 0 5 6 (70928930451697) false).map Grid.toRows)
private def box30300_7_gram106_left : Option (Grid 12) := box30300_7_gram106_leftRows.map Grid.ofRows
private theorem box30300_7_gram106_left_eq : splitChild? row30300Orientation.signs box30300_7_gram106_run0 0 0 5 6 (70928930451697) false = box30300_7_gram106_left := by decide +kernel

private def box30300_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram106_run0 0 0 5 6 (70928930451697) true).map Grid.toRows)
private def box30300_7_gram106_right : Option (Grid 12) := box30300_7_gram106_rightRows.map Grid.ofRows
private theorem box30300_7_gram106_right_eq : splitChild? row30300Orientation.signs box30300_7_gram106_run0 0 0 5 6 (70928930451697) true = box30300_7_gram106_right := by decide +kernel

private def box30300_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram106_left.bind (run row30300Orientation.signs 32 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4219492547432a6b153613120321075ba53a8b598439874b672b6b496b19676a58195a365b26582654265b165a165816531652165619498648564965453625361))).map Grid.toRows)
private def box30300_7_gram107_run0 : Option (Grid 12) := box30300_7_gram107_run0Rows.map Grid.ofRows
private theorem box30300_7_gram107_run0_eq : (box30300_7_gram106_left.bind (run row30300Orientation.signs 32 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4219492547432a6b153613120321075ba53a8b598439874b672b6b496b19676a58195a365b26582654265b165a165816531652165619498648564965453625361)) = box30300_7_gram107_run0 := by decide +kernel

private def box30300_7_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram107_run0.bind (run row30300Orientation.signs 23 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4))).map Grid.toRows)
private def box30300_7_gram107_run32 : Option (Grid 12) := box30300_7_gram107_run32Rows.map Grid.ofRows
private theorem box30300_7_gram107_run32_eq : (box30300_7_gram107_run0.bind (run row30300Orientation.signs 23 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4)) = box30300_7_gram107_run32 := by decide +kernel

private theorem box30300_7_gram107_run : box30300_7_gram106_left.bind (run row30300Orientation.signs 55 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4219492547432a6b153613120321075ba53a8b598439874b672b6b496b19676a58195a365b26582654265b165a165816531652165619498648564965453625361) = box30300_7_gram107_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4219492547432a6b153613120321075ba53a8b598439874b672b6b496b19676a58195a365b26582654265b165a165816531652165619498648564965453625361 box30300_7_gram107_run0_eq (box30300_7_gram107_run32_eq)

def box30300_7_gram107 : Tree 12 := .close 55 0x9873875393825362973293613120321075ba87b9b59853983298319893b763b7b3a797b5b385b865a36575a472a4219492547432a6b153613120321075ba53a8b598439874b672b6b496b19676a58195a365b26582654265b165a165816531652165619498648564965453625361
private theorem box30300_7_gram107_checked : box30300_7_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram107_run (by decide +kernel)

private def box30300_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram106_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79732a361321063a893b7b3a772b697b5a195b385a365b265316572a4a954815453429361536192514251312075bab598a98682652165619498648564a6549654))).map Grid.toRows)
private def box30300_7_gram108_run0 : Option (Grid 12) := box30300_7_gram108_run0Rows.map Grid.ofRows
private theorem box30300_7_gram108_run0_eq : (box30300_7_gram106_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79732a361321063a893b7b3a772b697b5a195b385a365b265316572a4a954815453429361536192514251312075bab598a98682652165619498648564a6549654)) = box30300_7_gram108_run0 := by decide +kernel

private def box30300_7_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram108_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7))).map Grid.toRows)
private def box30300_7_gram108_run32 : Option (Grid 12) := box30300_7_gram108_run32Rows.map Grid.ofRows
private theorem box30300_7_gram108_run32_eq : (box30300_7_gram108_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7)) = box30300_7_gram108_run32 := by decide +kernel

private theorem box30300_7_gram108_run : box30300_7_gram106_right.bind (run row30300Orientation.signs 37 0x32103298319893b7b3a79732a361321063a893b7b3a772b697b5a195b385a365b265316572a4a954815453429361536192514251312075bab598a98682652165619498648564a6549654) = box30300_7_gram108_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x32103298319893b7b3a79732a361321063a893b7b3a772b697b5a195b385a365b265316572a4a954815453429361536192514251312075bab598a98682652165619498648564a6549654 box30300_7_gram108_run0_eq (box30300_7_gram108_run32_eq)

def box30300_7_gram108 : Tree 12 := .close 37 0x32103298319893b7b3a79732a361321063a893b7b3a772b697b5a195b385a365b265316572a4a954815453429361536192514251312075bab598a98682652165619498648564a6549654
private theorem box30300_7_gram108_checked : box30300_7_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram108_run (by decide +kernel)

def box30300_7_gram106 : Tree 12 := .split 23 0x9361531093b8b59872a49864a6b1ba61b3619651425150213120b29874a582652165b19421948564965491546154 5 6 (70928930451697) box30300_7_gram107 box30300_7_gram108
private theorem box30300_7_gram106_checked : box30300_7_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram105_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram106_run box30300_7_gram106_left_eq box30300_7_gram106_right_eq box30300_7_gram107_checked box30300_7_gram108_checked

private def box30300_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram105_right.bind (run row30300Orientation.signs 32 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b495719596857465216575a471a4618498648164ba61405153203210b598b2988195968574658265b1658165216575a4b1946194219461848564a6549654a254915481545042))).map Grid.toRows)
private def box30300_7_gram109_run0 : Option (Grid 12) := box30300_7_gram109_run0Rows.map Grid.ofRows
private theorem box30300_7_gram109_run0_eq : (box30300_7_gram105_right.bind (run row30300Orientation.signs 32 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b495719596857465216575a471a4618498648164ba61405153203210b598b2988195968574658265b1658165216575a4b1946194219461848564a6549654a254915481545042)) = box30300_7_gram109_run0 := by decide +kernel

private def box30300_7_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram109_run0.bind (run row30300Orientation.signs 32 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b49571959685))).map Grid.toRows)
private def box30300_7_gram109_run32 : Option (Grid 12) := box30300_7_gram109_run32Rows.map Grid.ofRows
private theorem box30300_7_gram109_run32_eq : (box30300_7_gram109_run0.bind (run row30300Orientation.signs 32 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b49571959685)) = box30300_7_gram109_run32 := by decide +kernel

private def box30300_7_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram109_run32.bind (run row30300Orientation.signs 19 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b198))).map Grid.toRows)
private def box30300_7_gram109_run64 : Option (Grid 12) := box30300_7_gram109_run64Rows.map Grid.ofRows
private theorem box30300_7_gram109_run64_eq : (box30300_7_gram109_run32.bind (run row30300Orientation.signs 19 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b198)) = box30300_7_gram109_run64 := by decide +kernel

private theorem box30300_7_gram109_run : box30300_7_gram105_right.bind (run row30300Orientation.signs 83 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b495719596857465216575a471a4618498648164ba61405153203210b598b2988195968574658265b1658165216575a4b1946194219461848564a6549654a254915481545042) = box30300_7_gram109_run64 :=
  run_from_eq row30300Orientation.signs 32 51 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b495719596857465216575a471a4618498648164ba61405153203210b598b2988195968574658265b1658165216575a4b1946194219461848564a6549654a254915481545042 box30300_7_gram109_run0_eq (run_from_eq row30300Orientation.signs 32 19 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b49571959685 box30300_7_gram109_run32_eq (box30300_7_gram109_run64_eq))

def box30300_7_gram109 : Tree 12 := .close 83 0x6532321063a85398319893b7b376b38598649732a6b176a1a36193615361321063a8b598b19893b772b6b37697b5a1b576a571959685b385a365b26575a472a498645342a6b1ba6197615361925142513140312075ba74b9b598b19897b576a5b495719596857465216575a471a4618498648164ba61405153203210b598b2988195968574658265b1658165216575a4b1946194219461848564a6549654a254915481545042
private theorem box30300_7_gram109_checked : box30300_7_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram105_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram109_run (by decide +kernel)

def box30300_7_gram105 : Tree 12 := .split 5 0x8165b46574658564a654 4 5 (121453039846209) box30300_7_gram106 box30300_7_gram109
private theorem box30300_7_gram105_checked : box30300_7_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram101_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram105_run box30300_7_gram105_left_eq box30300_7_gram105_right_eq box30300_7_gram106_checked box30300_7_gram109_checked

def box30300_7_gram101 : Tree 12 := .split 1 0x9154 5 6 (63817169168995) box30300_7_gram102 box30300_7_gram105
private theorem box30300_7_gram101_checked : box30300_7_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram100_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram101_run box30300_7_gram101_left_eq box30300_7_gram101_right_eq box30300_7_gram102_checked box30300_7_gram105_checked

private def box30300_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram100_right.bind (run row30300Orientation.signs 21 0x3140b1987465816575a46184405181959685b46574658165b194619421948564a6549654a25491545042))).map Grid.toRows)
private def box30300_7_gram110_run0 : Option (Grid 12) := box30300_7_gram110_run0Rows.map Grid.ofRows
private theorem box30300_7_gram110_run0_eq : (box30300_7_gram100_right.bind (run row30300Orientation.signs 21 0x3140b1987465816575a46184405181959685b46574658165b194619421948564a6549654a25491545042)) = box30300_7_gram110_run0 := by decide +kernel

private theorem box30300_7_gram110_run : box30300_7_gram100_right.bind (run row30300Orientation.signs 21 0x3140b1987465816575a46184405181959685b46574658165b194619421948564a6549654a25491545042) = box30300_7_gram110_run0 :=
  box30300_7_gram110_run0_eq

private def box30300_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram110_run0 0 0 5 6 (63817169168995) false).map Grid.toRows)
private def box30300_7_gram110_left : Option (Grid 12) := box30300_7_gram110_leftRows.map Grid.ofRows
private theorem box30300_7_gram110_left_eq : splitChild? row30300Orientation.signs box30300_7_gram110_run0 0 0 5 6 (63817169168995) false = box30300_7_gram110_left := by decide +kernel

private def box30300_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram110_run0 0 0 5 6 (63817169168995) true).map Grid.toRows)
private def box30300_7_gram110_right : Option (Grid 12) := box30300_7_gram110_rightRows.map Grid.ofRows
private theorem box30300_7_gram110_right_eq : splitChild? row30300Orientation.signs box30300_7_gram110_run0 0 0 5 6 (63817169168995) true = box30300_7_gram110_right := by decide +kernel

private def box30300_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram110_left.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba61536142514051312075ba74b9b598b29897b5b4959685b86574658165216575a4618421849864504275bab5984286968574658265b165816575a4618498648564ba61))).map Grid.toRows)
private def box30300_7_gram111_run0 : Option (Grid 12) := box30300_7_gram111_run0Rows.map Grid.ofRows
private theorem box30300_7_gram111_run0_eq : (box30300_7_gram110_left.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba61536142514051312075ba74b9b598b29897b5b4959685b86574658165216575a4618421849864504275bab5984286968574658265b165816575a4618498648564ba61)) = box30300_7_gram111_run0 := by decide +kernel

private def box30300_7_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram111_run0.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba615361))).map Grid.toRows)
private def box30300_7_gram111_run32 : Option (Grid 12) := box30300_7_gram111_run32Rows.map Grid.ofRows
private theorem box30300_7_gram111_run32_eq : (box30300_7_gram111_run0.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba615361)) = box30300_7_gram111_run32 := by decide +kernel

private def box30300_7_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram111_run32.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051))).map Grid.toRows)
private def box30300_7_gram111_run64 : Option (Grid 12) := box30300_7_gram111_run64Rows.map Grid.ofRows
private theorem box30300_7_gram111_run64_eq : (box30300_7_gram111_run32.bind (run row30300Orientation.signs 32 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051)) = box30300_7_gram111_run64 := by decide +kernel

private def box30300_7_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram111_run64.bind (run row30300Orientation.signs 9 0x729372839273726392535362973276b19361))).map Grid.toRows)
private def box30300_7_gram111_run96 : Option (Grid 12) := box30300_7_gram111_run96Rows.map Grid.ofRows
private theorem box30300_7_gram111_run96_eq : (box30300_7_gram111_run64.bind (run row30300Orientation.signs 9 0x729372839273726392535362973276b19361)) = box30300_7_gram111_run96 := by decide +kernel

private theorem box30300_7_gram111_run : box30300_7_gram110_left.bind (run row30300Orientation.signs 105 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba61536142514051312075ba74b9b598b29897b5b4959685b86574658165216575a4618421849864504275bab5984286968574658265b165816575a4618498648564ba61) = box30300_7_gram111_run96 :=
  run_from_eq row30300Orientation.signs 32 73 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba61536142514051312075ba74b9b598b29897b5b4959685b86574658165216575a4618421849864504275bab5984286968574658265b165816575a4618498648564ba61 box30300_7_gram111_run0_eq (run_from_eq row30300Orientation.signs 32 41 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba615361 box30300_7_gram111_run32_eq (run_from_eq row30300Orientation.signs 32 9 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051 box30300_7_gram111_run64_eq (box30300_7_gram111_run96_eq)))

def box30300_7_gram111 : Tree 12 := .close 105 0x729372839273726392535362973276b1936171303120321087b95398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432936153614051314031204310321075ba74b9b59893b763b772b642b6b37697b576a5b2a5b4959685b38563859285b865b2658165216575a472a46184986453425042ba61536142514051312075ba74b9b598b29897b5b4959685b86574658165216575a4618421849864504275bab5984286968574658265b165816575a4618498648564ba61
private theorem box30300_7_gram111_checked : box30300_7_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram111_run (by decide +kernel)

private def box30300_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram110_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a58195b3859285b8658265216575a4986485649654915453825362534293613120321075ba93b8b598219854867465826598648564a6549654ba61))).map Grid.toRows)
private def box30300_7_gram112_run0 : Option (Grid 12) := box30300_7_gram112_run0Rows.map Grid.ofRows
private theorem box30300_7_gram112_run0_eq : (box30300_7_gram110_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a58195b3859285b8658265216575a4986485649654915453825362534293613120321075ba93b8b598219854867465826598648564a6549654ba61)) = box30300_7_gram112_run0 := by decide +kernel

private def box30300_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram112_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b376))).map Grid.toRows)
private def box30300_7_gram112_run32 : Option (Grid 12) := box30300_7_gram112_run32Rows.map Grid.ofRows
private theorem box30300_7_gram112_run32_eq : (box30300_7_gram112_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b376)) = box30300_7_gram112_run32 := by decide +kernel

private theorem box30300_7_gram112_run : box30300_7_gram110_right.bind (run row30300Orientation.signs 37 0x32103298319893b7b37697b576b576a58195b3859285b8658265216575a4986485649654915453825362534293613120321075ba93b8b598219854867465826598648564a6549654ba61) = box30300_7_gram112_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x32103298319893b7b37697b576b576a58195b3859285b8658265216575a4986485649654915453825362534293613120321075ba93b8b598219854867465826598648564a6549654ba61 box30300_7_gram112_run0_eq (box30300_7_gram112_run32_eq)

def box30300_7_gram112 : Tree 12 := .close 37 0x32103298319893b7b37697b576b576a58195b3859285b8658265216575a4986485649654915453825362534293613120321075ba93b8b598219854867465826598648564a6549654ba61
private theorem box30300_7_gram112_checked : box30300_7_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram112_run (by decide +kernel)

def box30300_7_gram110 : Tree 12 := .split 21 0x3140b1987465816575a46184405181959685b46574658165b194619421948564a6549654a25491545042 5 6 (63817169168995) box30300_7_gram111 box30300_7_gram112
private theorem box30300_7_gram110_checked : box30300_7_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram110_run box30300_7_gram110_left_eq box30300_7_gram110_right_eq box30300_7_gram111_checked box30300_7_gram112_checked

def box30300_7_gram100 : Tree 12 := .split 0 0x0 4 5 (128961093759040) box30300_7_gram101 box30300_7_gram110
theorem box30300_7_gram100_checked : box30300_7_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram90_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram100_run box30300_7_gram100_left_eq box30300_7_gram100_right_eq box30300_7_gram101_checked box30300_7_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
