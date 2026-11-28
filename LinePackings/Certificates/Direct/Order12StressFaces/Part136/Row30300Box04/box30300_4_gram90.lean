module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram80_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
private def box30300_4_gram90_run0 : Option (Grid 12) := box30300_4_gram90_run0Rows.map Grid.ofRows
private theorem box30300_4_gram90_run0_eq : (box30300_4_gram80_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_4_gram90_run0 := by decide +kernel

private theorem box30300_4_gram90_run : box30300_4_gram80_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_4_gram90_run0 :=
  box30300_4_gram90_run0_eq

private def box30300_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram90_run0 0 0 4 5 (128559437171848) false).map Grid.toRows)
private def box30300_4_gram90_left : Option (Grid 12) := box30300_4_gram90_leftRows.map Grid.ofRows
private theorem box30300_4_gram90_left_eq : splitChild? row30300Orientation.signs box30300_4_gram90_run0 0 0 4 5 (128559437171848) false = box30300_4_gram90_left := by decide +kernel

private def box30300_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram90_run0 0 0 4 5 (128559437171848) true).map Grid.toRows)
private def box30300_4_gram90_right : Option (Grid 12) := box30300_4_gram90_rightRows.map Grid.ofRows
private theorem box30300_4_gram90_right_eq : splitChild? row30300Orientation.signs box30300_4_gram90_run0 0 0 4 5 (128559437171848) true = box30300_4_gram90_right := by decide +kernel

private def box30300_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram90_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_4_gram91_run0 : Option (Grid 12) := box30300_4_gram91_run0Rows.map Grid.ofRows
private theorem box30300_4_gram91_run0_eq : (box30300_4_gram90_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_4_gram91_run0 := by decide +kernel

private theorem box30300_4_gram91_run : box30300_4_gram90_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_4_gram91_run0 :=
  box30300_4_gram91_run0_eq

private def box30300_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram91_run0 0 0 5 6 (62891517378802) false).map Grid.toRows)
private def box30300_4_gram91_left : Option (Grid 12) := box30300_4_gram91_leftRows.map Grid.ofRows
private theorem box30300_4_gram91_left_eq : splitChild? row30300Orientation.signs box30300_4_gram91_run0 0 0 5 6 (62891517378802) false = box30300_4_gram91_left := by decide +kernel

private def box30300_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram91_run0 0 0 5 6 (62891517378802) true).map Grid.toRows)
private def box30300_4_gram91_right : Option (Grid 12) := box30300_4_gram91_rightRows.map Grid.ofRows
private theorem box30300_4_gram91_right_eq : splitChild? row30300Orientation.signs box30300_4_gram91_run0 0 0 5 6 (62891517378802) true = box30300_4_gram91_right := by decide +kernel

private def box30300_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram91_left.bind (run row30300Orientation.signs 14 0xa361a6b1ba61b194b465b165316561949654965176a5746561545362))).map Grid.toRows)
private def box30300_4_gram92_run0 : Option (Grid 12) := box30300_4_gram92_run0Rows.map Grid.ofRows
private theorem box30300_4_gram92_run0_eq : (box30300_4_gram91_left.bind (run row30300Orientation.signs 14 0xa361a6b1ba61b194b465b165316561949654965176a5746561545362)) = box30300_4_gram92_run0 := by decide +kernel

private theorem box30300_4_gram92_run : box30300_4_gram91_left.bind (run row30300Orientation.signs 14 0xa361a6b1ba61b194b465b165316561949654965176a5746561545362) = box30300_4_gram92_run0 :=
  box30300_4_gram92_run0_eq

private def box30300_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram92_run0 0 0 4 5 (120164719236195) false).map Grid.toRows)
private def box30300_4_gram92_left : Option (Grid 12) := box30300_4_gram92_leftRows.map Grid.ofRows
private theorem box30300_4_gram92_left_eq : splitChild? row30300Orientation.signs box30300_4_gram92_run0 0 0 4 5 (120164719236195) false = box30300_4_gram92_left := by decide +kernel

private def box30300_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram92_run0 0 0 4 5 (120164719236195) true).map Grid.toRows)
private def box30300_4_gram92_right : Option (Grid 12) := box30300_4_gram92_rightRows.map Grid.ofRows
private theorem box30300_4_gram92_right_eq : splitChild? row30300Orientation.signs box30300_4_gram92_run0 0 0 4 5 (120164719236195) true = box30300_4_gram92_right := by decide +kernel

private def box30300_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram92_left.bind (run row30300Orientation.signs 32 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385b865b265a265316572a42194a9549254ba61a961a36153613120321075ba53a8b598b29874b6b496b196a6858265426531652165619421949864856496549154))).map Grid.toRows)
private def box30300_4_gram93_run0 : Option (Grid 12) := box30300_4_gram93_run0Rows.map Grid.ofRows
private theorem box30300_4_gram93_run0_eq : (box30300_4_gram92_left.bind (run row30300Orientation.signs 32 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385b865b265a265316572a42194a9549254ba61a961a36153613120321075ba53a8b598b29874b6b496b196a6858265426531652165619421949864856496549154)) = box30300_4_gram93_run0 := by decide +kernel

private def box30300_4_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram93_run0.bind (run row30300Orientation.signs 27 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385))).map Grid.toRows)
private def box30300_4_gram93_run32 : Option (Grid 12) := box30300_4_gram93_run32Rows.map Grid.ofRows
private theorem box30300_4_gram93_run32_eq : (box30300_4_gram93_run0.bind (run row30300Orientation.signs 27 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385)) = box30300_4_gram93_run32 := by decide +kernel

private theorem box30300_4_gram93_run : box30300_4_gram92_left.bind (run row30300Orientation.signs 59 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385b865b265a265316572a42194a9549254ba61a961a36153613120321075ba53a8b598b29874b6b496b196a6858265426531652165619421949864856496549154) = box30300_4_gram93_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385b865b265a265316572a42194a9549254ba61a961a36153613120321075ba53a8b598b29874b6b496b196a6858265426531652165619421949864856496549154 box30300_4_gram93_run0_eq (box30300_4_gram93_run32_eq)

def box30300_4_gram93 : Tree 12 := .close 59 0x329797a593a592a572a575b3a973a2539732a36193615361a941a6313120321075ba53a8a3b793b7b3a772b697b5a195a985b3856385b865b265a265316572a42194a9549254ba61a961a36153613120321075ba53a8b598b29874b6b496b196a6858265426531652165619421949864856496549154
private theorem box30300_4_gram93_checked : box30300_4_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram92_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram93_run (by decide +kernel)

private def box30300_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram92_right.bind (run row30300Orientation.signs 32 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a772b697b5b385b865b465b2654265316572a44352a3615361925142513120b598b29874b6b496a68574658265816521656194219498648564a6549654a2549154))).map Grid.toRows)
private def box30300_4_gram94_run0 : Option (Grid 12) := box30300_4_gram94_run0Rows.map Grid.ofRows
private theorem box30300_4_gram94_run0_eq : (box30300_4_gram92_right.bind (run row30300Orientation.signs 32 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a772b697b5b385b865b465b2654265316572a44352a3615361925142513120b598b29874b6b496a68574658265816521656194219498648564a6549654a2549154)) = box30300_4_gram94_run0 := by decide +kernel

private def box30300_4_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram94_run0.bind (run row30300Orientation.signs 28 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a7))).map Grid.toRows)
private def box30300_4_gram94_run32 : Option (Grid 12) := box30300_4_gram94_run32Rows.map Grid.ofRows
private theorem box30300_4_gram94_run32_eq : (box30300_4_gram94_run0.bind (run row30300Orientation.signs 28 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a7)) = box30300_4_gram94_run32 := by decide +kernel

private theorem box30300_4_gram94_run : box30300_4_gram92_right.bind (run row30300Orientation.signs 60 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a772b697b5b385b865b465b2654265316572a44352a3615361925142513120b598b29874b6b496a68574658265816521656194219498648564a6549654a2549154) = box30300_4_gram94_run32 :=
  run_from_eq row30300Orientation.signs 32 28 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a772b697b5b385b865b465b2654265316572a44352a3615361925142513120b598b29874b6b496a68574658265816521656194219498648564a6549654a2549154 box30300_4_gram94_run0_eq (box30300_4_gram94_run32_eq)

def box30300_4_gram94 : Tree 12 := .close 60 0x9273726376b1936171303210319893b763b7719676a57195b385b86575a470429732743293614051321075ba74b953a8b598a3b793b7b3a772b697b5b385b865b465b2654265316572a44352a3615361925142513120b598b29874b6b496a68574658265816521656194219498648564a6549654a2549154
private theorem box30300_4_gram94_checked : box30300_4_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram92_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram94_run (by decide +kernel)

def box30300_4_gram92 : Tree 12 := .split 14 0xa361a6b1ba61b194b465b165316561949654965176a5746561545362 4 5 (120164719236195) box30300_4_gram93 box30300_4_gram94
private theorem box30300_4_gram92_checked : box30300_4_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram91_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram92_run box30300_4_gram92_left_eq box30300_4_gram92_right_eq box30300_4_gram93_checked box30300_4_gram94_checked

private def box30300_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram91_right.bind (run row30300Orientation.signs 8 0x93b8b361b1943120b4657465b1652165))).map Grid.toRows)
private def box30300_4_gram95_run0 : Option (Grid 12) := box30300_4_gram95_run0Rows.map Grid.ofRows
private theorem box30300_4_gram95_run0_eq : (box30300_4_gram91_right.bind (run row30300Orientation.signs 8 0x93b8b361b1943120b4657465b1652165)) = box30300_4_gram95_run0 := by decide +kernel

private theorem box30300_4_gram95_run : box30300_4_gram91_right.bind (run row30300Orientation.signs 8 0x93b8b361b1943120b4657465b1652165) = box30300_4_gram95_run0 :=
  box30300_4_gram95_run0_eq

private def box30300_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram95_run0 0 0 4 5 (120164719236195) false).map Grid.toRows)
private def box30300_4_gram95_left : Option (Grid 12) := box30300_4_gram95_leftRows.map Grid.ofRows
private theorem box30300_4_gram95_left_eq : splitChild? row30300Orientation.signs box30300_4_gram95_run0 0 0 4 5 (120164719236195) false = box30300_4_gram95_left := by decide +kernel

private def box30300_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram95_run0 0 0 4 5 (120164719236195) true).map Grid.toRows)
private def box30300_4_gram95_right : Option (Grid 12) := box30300_4_gram95_rightRows.map Grid.ofRows
private theorem box30300_4_gram95_right_eq : splitChild? row30300Orientation.signs box30300_4_gram95_run0 0 0 4 5 (120164719236195) true = box30300_4_gram95_right := by decide +kernel

private def box30300_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram95_left.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b697b5a195b465a265426581644251a941312075bab5985398b29881652165619498649654a6b1ba61936196519251312082652165b19421948564965491546154))).map Grid.toRows)
private def box30300_4_gram96_run0 : Option (Grid 12) := box30300_4_gram96_run0Rows.map Grid.ofRows
private theorem box30300_4_gram96_run0_eq : (box30300_4_gram95_left.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b697b5a195b465a265426581644251a941312075bab5985398b29881652165619498649654a6b1ba61936196519251312082652165b19421948564965491546154)) = box30300_4_gram96_run0 := by decide +kernel

private def box30300_4_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram96_run0.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b6))).map Grid.toRows)
private def box30300_4_gram96_run32 : Option (Grid 12) := box30300_4_gram96_run32Rows.map Grid.ofRows
private theorem box30300_4_gram96_run32_eq : (box30300_4_gram96_run0.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b6)) = box30300_4_gram96_run32 := by decide +kernel

private def box30300_4_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram96_run32.bind (run row30300Orientation.signs 1 0x9231))).map Grid.toRows)
private def box30300_4_gram96_run64 : Option (Grid 12) := box30300_4_gram96_run64Rows.map Grid.ofRows
private theorem box30300_4_gram96_run64_eq : (box30300_4_gram96_run32.bind (run row30300Orientation.signs 1 0x9231)) = box30300_4_gram96_run64 := by decide +kernel

private theorem box30300_4_gram96_run : box30300_4_gram95_left.bind (run row30300Orientation.signs 65 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b697b5a195b465a265426581644251a941312075bab5985398b29881652165619498649654a6b1ba61936196519251312082652165b19421948564965491546154) = box30300_4_gram96_run64 :=
  run_from_eq row30300Orientation.signs 32 33 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b697b5a195b465a265426581644251a941312075bab5985398b29881652165619498649654a6b1ba61936196519251312082652165b19421948564965491546154 box30300_4_gram96_run0_eq (run_from_eq row30300Orientation.signs 32 1 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b6 box30300_4_gram96_run32_eq (box30300_4_gram96_run64_eq))

def box30300_4_gram96 : Tree 12 := .close 65 0x9231213031203298319893b7b3a79732a3619361321093b7b3a797b5b365316572a4a6b1a361536175ba74b9a1953165b1942194a9549254a9425342a6b1ba6172b697b5a195b465a265426581644251a941312075bab5985398b29881652165619498649654a6b1ba61936196519251312082652165b19421948564965491546154
private theorem box30300_4_gram96_checked : box30300_4_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram96_run (by decide +kernel)

private def box30300_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram95_right.bind (run row30300Orientation.signs 32 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b59897b59685216575a4b194618498648164b598539896857465618498648154936140513140b298819596858265b165619421948564a6549654a254915450424051))).map Grid.toRows)
private def box30300_4_gram97_run0 : Option (Grid 12) := box30300_4_gram97_run0Rows.map Grid.ofRows
private theorem box30300_4_gram97_run0_eq : (box30300_4_gram95_right.bind (run row30300Orientation.signs 32 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b59897b59685216575a4b194618498648164b598539896857465618498648154936140513140b298819596858265b165619421948564a6549654a254915450424051)) = box30300_4_gram97_run0 := by decide +kernel

private def box30300_4_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram97_run0.bind (run row30300Orientation.signs 32 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b598))).map Grid.toRows)
private def box30300_4_gram97_run32 : Option (Grid 12) := box30300_4_gram97_run32Rows.map Grid.ofRows
private theorem box30300_4_gram97_run32_eq : (box30300_4_gram97_run0.bind (run row30300Orientation.signs 32 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b598)) = box30300_4_gram97_run32 := by decide +kernel

private def box30300_4_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram97_run32.bind (run row30300Orientation.signs 29 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4))).map Grid.toRows)
private def box30300_4_gram97_run64 : Option (Grid 12) := box30300_4_gram97_run64Rows.map Grid.ofRows
private theorem box30300_4_gram97_run64_eq : (box30300_4_gram97_run32.bind (run row30300Orientation.signs 29 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4)) = box30300_4_gram97_run64 := by decide +kernel

private theorem box30300_4_gram97_run : box30300_4_gram95_right.bind (run row30300Orientation.signs 93 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b59897b59685216575a4b194618498648164b598539896857465618498648154936140513140b298819596858265b165619421948564a6549654a254915450424051) = box30300_4_gram97_run64 :=
  run_from_eq row30300Orientation.signs 32 61 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b59897b59685216575a4b194618498648164b598539896857465618498648154936140513140b298819596858265b165619421948564a6549654a254915450424051 box30300_4_gram97_run0_eq (run_from_eq row30300Orientation.signs 32 29 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b598 box30300_4_gram97_run32_eq (box30300_4_gram97_run64_eq))

def box30300_4_gram97 : Tree 12 := .close 93 0x327472547293758343825362973274329361321087b974b963a85398319893b7b3a79732a36193613140321063a893b797b5b495a19575a472a4a9427432a36140513140321075ba74b9b59872b697b5b495b385b265a26572a49864439253425042a6b1ba619361536192514251405150213140312074b9b59897b59685216575a4b194618498648164b598539896857465618498648154936140513140b298819596858265b165619421948564a6549654a254915450424051
private theorem box30300_4_gram97_checked : box30300_4_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram97_run (by decide +kernel)

def box30300_4_gram95 : Tree 12 := .split 8 0x93b8b361b1943120b4657465b1652165 4 5 (120164719236195) box30300_4_gram96 box30300_4_gram97
private theorem box30300_4_gram95_checked : box30300_4_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram91_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram95_run box30300_4_gram95_left_eq box30300_4_gram95_right_eq box30300_4_gram96_checked box30300_4_gram97_checked

def box30300_4_gram91 : Tree 12 := .split 2 0x21949154 5 6 (62891517378802) box30300_4_gram92 box30300_4_gram95
private theorem box30300_4_gram91_checked : box30300_4_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram90_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram91_run box30300_4_gram91_left_eq box30300_4_gram91_right_eq box30300_4_gram92_checked box30300_4_gram95_checked

private def box30300_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram90_right.bind (run row30300Orientation.signs 11 0x314081959685b465b1948564a6549654a25491544051))).map Grid.toRows)
private def box30300_4_gram98_run0 : Option (Grid 12) := box30300_4_gram98_run0Rows.map Grid.ofRows
private theorem box30300_4_gram98_run0_eq : (box30300_4_gram90_right.bind (run row30300Orientation.signs 11 0x314081959685b465b1948564a6549654a25491544051)) = box30300_4_gram98_run0 := by decide +kernel

private theorem box30300_4_gram98_run : box30300_4_gram90_right.bind (run row30300Orientation.signs 11 0x314081959685b465b1948564a6549654a25491544051) = box30300_4_gram98_run0 :=
  box30300_4_gram98_run0_eq

private def box30300_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram98_run0 0 0 5 6 (62891517378802) false).map Grid.toRows)
private def box30300_4_gram98_left : Option (Grid 12) := box30300_4_gram98_leftRows.map Grid.ofRows
private theorem box30300_4_gram98_left_eq : splitChild? row30300Orientation.signs box30300_4_gram98_run0 0 0 5 6 (62891517378802) false = box30300_4_gram98_left := by decide +kernel

private def box30300_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram98_run0 0 0 5 6 (62891517378802) true).map Grid.toRows)
private def box30300_4_gram98_right : Option (Grid 12) := box30300_4_gram98_rightRows.map Grid.ofRows
private theorem box30300_4_gram98_right_eq : splitChild? row30300Orientation.signs box30300_4_gram98_run0 0 0 5 6 (62891517378802) true = box30300_4_gram98_right := by decide +kernel

private def box30300_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram98_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9b59842b697b5b4959685b865b26581652165618421849864ba61405175ba93b8b598b298b198968581656184986453425042ba61428696857465826581658564))).map Grid.toRows)
private def box30300_4_gram99_run0 : Option (Grid 12) := box30300_4_gram99_run0Rows.map Grid.ofRows
private theorem box30300_4_gram99_run0_eq : (box30300_4_gram98_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9b59842b697b5b4959685b865b26581652165618421849864ba61405175ba93b8b598b298b198968581656184986453425042ba61428696857465826581658564)) = box30300_4_gram99_run0 := by decide +kernel

private def box30300_4_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram99_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9))).map Grid.toRows)
private def box30300_4_gram99_run32 : Option (Grid 12) := box30300_4_gram99_run32Rows.map Grid.ofRows
private theorem box30300_4_gram99_run32_eq : (box30300_4_gram99_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9)) = box30300_4_gram99_run32 := by decide +kernel

private def box30300_4_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram99_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a4))).map Grid.toRows)
private def box30300_4_gram99_run64 : Option (Grid 12) := box30300_4_gram99_run64Rows.map Grid.ofRows
private theorem box30300_4_gram99_run64_eq : (box30300_4_gram99_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a4)) = box30300_4_gram99_run64 := by decide +kernel

private theorem box30300_4_gram99_run : box30300_4_gram98_left.bind (run row30300Orientation.signs 96 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9b59842b697b5b4959685b865b26581652165618421849864ba61405175ba93b8b598b298b198968581656184986453425042ba61428696857465826581658564) = box30300_4_gram99_run64 :=
  run_from_eq row30300Orientation.signs 32 64 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9b59842b697b5b4959685b865b26581652165618421849864ba61405175ba93b8b598b298b198968581656184986453425042ba61428696857465826581658564 box30300_4_gram99_run0_eq (run_from_eq row30300Orientation.signs 32 32 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9 box30300_4_gram99_run32_eq (box30300_4_gram99_run64_eq))

def box30300_4_gram99 : Tree 12 := .close 96 0x9321213031203298319893b7b37676b5b38563859285765475838273973253613120321075ba87b974b9b5985398319893b772b6b495b385b865b265216572a46184986497327432ba6193613120321074b9b598b19893b772b642b697b5b4959685b3859285b8654365b2658165216572a46184986453613140312075ba74b9b59842b697b5b4959685b865b26581652165618421849864ba61405175ba93b8b598b298b198968581656184986453425042ba61428696857465826581658564
private theorem box30300_4_gram99_checked : box30300_4_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram99_run (by decide +kernel)

private def box30300_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram98_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b37697b576a59285b265216575a472a42194618498648164b3615320321075bab598b298b198219854869685928574658265b1658165619498648564a6549654ba61))).map Grid.toRows)
private def box30300_4_gram100_run0 : Option (Grid 12) := box30300_4_gram100_run0Rows.map Grid.ofRows
private theorem box30300_4_gram100_run0_eq : (box30300_4_gram98_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b37697b576a59285b265216575a472a42194618498648164b3615320321075bab598b298b198219854869685928574658265b1658165619498648564a6549654ba61)) = box30300_4_gram100_run0 := by decide +kernel

private def box30300_4_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram100_run0.bind (run row30300Orientation.signs 18 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b376))).map Grid.toRows)
private def box30300_4_gram100_run32 : Option (Grid 12) := box30300_4_gram100_run32Rows.map Grid.ofRows
private theorem box30300_4_gram100_run32_eq : (box30300_4_gram100_run0.bind (run row30300Orientation.signs 18 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b376)) = box30300_4_gram100_run32 := by decide +kernel

private theorem box30300_4_gram100_run : box30300_4_gram98_right.bind (run row30300Orientation.signs 50 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b37697b576a59285b265216575a472a42194618498648164b3615320321075bab598b298b198219854869685928574658265b1658165619498648564a6549654ba61) = box30300_4_gram100_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b37697b576a59285b265216575a472a42194618498648164b3615320321075bab598b298b198219854869685928574658265b1658165619498648564a6549654ba61 box30300_4_gram100_run0_eq (box30300_4_gram100_run32_eq)

def box30300_4_gram100 : Tree 12 := .close 50 0x93b7b37676b576a5b385534297329361536142513120321075ba93b8b59893b772b6b37697b576a59285b265216575a472a42194618498648164b3615320321075bab598b298b198219854869685928574658265b1658165619498648564a6549654ba61
private theorem box30300_4_gram100_checked : box30300_4_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram100_run (by decide +kernel)

def box30300_4_gram98 : Tree 12 := .split 11 0x314081959685b465b1948564a6549654a25491544051 5 6 (62891517378802) box30300_4_gram99 box30300_4_gram100
private theorem box30300_4_gram98_checked : box30300_4_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram90_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram98_run box30300_4_gram98_left_eq box30300_4_gram98_right_eq box30300_4_gram99_checked box30300_4_gram100_checked

def box30300_4_gram90 : Tree 12 := .split 1 0xa654 4 5 (128559437171848) box30300_4_gram91 box30300_4_gram98
theorem box30300_4_gram90_checked : box30300_4_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram90_run box30300_4_gram90_left_eq box30300_4_gram90_right_eq box30300_4_gram91_checked box30300_4_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
