module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram46_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_8_gram56_run0 : Option (Grid 12) := box30300_8_gram56_run0Rows.map Grid.ofRows
private theorem box30300_8_gram56_run0_eq : (box30300_8_gram46_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_8_gram56_run0 := by decide +kernel

private theorem box30300_8_gram56_run : box30300_8_gram46_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_8_gram56_run0 :=
  box30300_8_gram56_run0_eq

private def box30300_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram56_run0 0 0 4 5 (103116809605574) false).map Grid.toRows)
private def box30300_8_gram56_left : Option (Grid 12) := box30300_8_gram56_leftRows.map Grid.ofRows
private theorem box30300_8_gram56_left_eq : splitChild? row30300Orientation.signs box30300_8_gram56_run0 0 0 4 5 (103116809605574) false = box30300_8_gram56_left := by decide +kernel

private def box30300_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram56_run0 0 0 4 5 (103116809605574) true).map Grid.toRows)
private def box30300_8_gram56_right : Option (Grid 12) := box30300_8_gram56_rightRows.map Grid.ofRows
private theorem box30300_8_gram56_right_eq : splitChild? row30300Orientation.signs box30300_8_gram56_run0 0 0 4 5 (103116809605574) true = box30300_8_gram56_right := by decide +kernel

private def box30300_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram56_left.bind (run row30300Orientation.signs 4 0xb194219496549154))).map Grid.toRows)
private def box30300_8_gram57_run0 : Option (Grid 12) := box30300_8_gram57_run0Rows.map Grid.ofRows
private theorem box30300_8_gram57_run0_eq : (box30300_8_gram56_left.bind (run row30300Orientation.signs 4 0xb194219496549154)) = box30300_8_gram57_run0 := by decide +kernel

private theorem box30300_8_gram57_run : box30300_8_gram56_left.bind (run row30300Orientation.signs 4 0xb194219496549154) = box30300_8_gram57_run0 :=
  box30300_8_gram57_run0_eq

private def box30300_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram57_run0 0 0 5 6 (95647496589175) false).map Grid.toRows)
private def box30300_8_gram57_left : Option (Grid 12) := box30300_8_gram57_leftRows.map Grid.ofRows
private theorem box30300_8_gram57_left_eq : splitChild? row30300Orientation.signs box30300_8_gram57_run0 0 0 5 6 (95647496589175) false = box30300_8_gram57_left := by decide +kernel

private def box30300_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram57_run0 0 0 5 6 (95647496589175) true).map Grid.toRows)
private def box30300_8_gram57_right : Option (Grid 12) := box30300_8_gram57_rightRows.map Grid.ofRows
private theorem box30300_8_gram57_right_eq : splitChild? row30300Orientation.signs box30300_8_gram57_run0 0 0 5 6 (95647496589175) true = box30300_8_gram57_right := by decide +kernel

private def box30300_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram57_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120746521656154))).map Grid.toRows)
private def box30300_8_gram58_run0 : Option (Grid 12) := box30300_8_gram58_run0Rows.map Grid.ofRows
private theorem box30300_8_gram58_run0_eq : (box30300_8_gram57_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120746521656154)) = box30300_8_gram58_run0 := by decide +kernel

private theorem box30300_8_gram58_run : box30300_8_gram57_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120746521656154) = box30300_8_gram58_run0 :=
  box30300_8_gram58_run0_eq

private def box30300_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram58_run0 0 0 4 5 (97339254233611) false).map Grid.toRows)
private def box30300_8_gram58_left : Option (Grid 12) := box30300_8_gram58_leftRows.map Grid.ofRows
private theorem box30300_8_gram58_left_eq : splitChild? row30300Orientation.signs box30300_8_gram58_run0 0 0 4 5 (97339254233611) false = box30300_8_gram58_left := by decide +kernel

private def box30300_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram58_run0 0 0 4 5 (97339254233611) true).map Grid.toRows)
private def box30300_8_gram58_right : Option (Grid 12) := box30300_8_gram58_rightRows.map Grid.ofRows
private theorem box30300_8_gram58_right_eq : splitChild? row30300Orientation.signs box30300_8_gram58_run0 0 0 4 5 (97339254233611) true = box30300_8_gram58_right := by decide +kernel

private def box30300_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram58_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba619361321093b7b3a772b697b5a195b385a365b265316572a4a954a2549254ba615361312053a8b5985398b298a98674a58195a68582654265216561949864856496549154))).map Grid.toRows)
private def box30300_8_gram59_run0 : Option (Grid 12) := box30300_8_gram59_run0Rows.map Grid.ofRows
private theorem box30300_8_gram59_run0_eq : (box30300_8_gram58_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba619361321093b7b3a772b697b5a195b385a365b265316572a4a954a2549254ba615361312053a8b5985398b298a98674a58195a68582654265216561949864856496549154)) = box30300_8_gram59_run0 := by decide +kernel

private def box30300_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram59_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a7b385a36553629732ba6193613210))).map Grid.toRows)
private def box30300_8_gram59_run32 : Option (Grid 12) := box30300_8_gram59_run32Rows.map Grid.ofRows
private theorem box30300_8_gram59_run32_eq : (box30300_8_gram59_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a7b385a36553629732ba6193613210)) = box30300_8_gram59_run32 := by decide +kernel

private theorem box30300_8_gram59_run : box30300_8_gram58_left.bind (run row30300Orientation.signs 44 0x32103298319893b7b3a7b385a36553629732ba619361321093b7b3a772b697b5a195b385a365b265316572a4a954a2549254ba615361312053a8b5985398b298a98674a58195a68582654265216561949864856496549154) = box30300_8_gram59_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b3a7b385a36553629732ba619361321093b7b3a772b697b5a195b385a365b265316572a4a954a2549254ba615361312053a8b5985398b298a98674a58195a68582654265216561949864856496549154 box30300_8_gram59_run0_eq (box30300_8_gram59_run32_eq)

def box30300_8_gram59 : Tree 12 := .close 44 0x32103298319893b7b3a7b385a36553629732ba619361321093b7b3a772b697b5a195b385a365b265316572a4a954a2549254ba615361312053a8b5985398b298a98674a58195a68582654265216561949864856496549154
private theorem box30300_8_gram59_checked : box30300_8_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram59_run (by decide +kernel)

private def box30300_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a361536190515021312075bab5985398b298216561949864a9549654a2549254815460525042a6b1ba61936196514051a94150218265426581652165b1948564a654a154915461544251))).map Grid.toRows)
private def box30300_8_gram60_run0 : Option (Grid 12) := box30300_8_gram60_run0Rows.map Grid.ofRows
private theorem box30300_8_gram60_run0_eq : (box30300_8_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a361536190515021312075bab5985398b298216561949864a9549654a2549254815460525042a6b1ba61936196514051a94150218265426581652165b1948564a654a154915461544251)) = box30300_8_gram60_run0 := by decide +kernel

private def box30300_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram60_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a3615361905150213120))).map Grid.toRows)
private def box30300_8_gram60_run32 : Option (Grid 12) := box30300_8_gram60_run32Rows.map Grid.ofRows
private theorem box30300_8_gram60_run32_eq : (box30300_8_gram60_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a3615361905150213120)) = box30300_8_gram60_run32 := by decide +kernel

private def box30300_8_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram60_run32.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7a395b3855362973232105398))).map Grid.toRows)
private def box30300_8_gram60_run64 : Option (Grid 12) := box30300_8_gram60_run64Rows.map Grid.ofRows
private theorem box30300_8_gram60_run64_eq : (box30300_8_gram60_run32.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7a395b3855362973232105398)) = box30300_8_gram60_run64 := by decide +kernel

private theorem box30300_8_gram60_run : box30300_8_gram58_right.bind (run row30300Orientation.signs 75 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a361536190515021312075bab5985398b298216561949864a9549654a2549254815460525042a6b1ba61936196514051a94150218265426581652165b1948564a654a154915461544251) = box30300_8_gram60_run64 :=
  run_from_eq row30300Orientation.signs 32 43 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a361536190515021312075bab5985398b298216561949864a9549654a2549254815460525042a6b1ba61936196514051a94150218265426581652165b1948564a654a154915461544251 box30300_8_gram60_run0_eq (run_from_eq row30300Orientation.signs 32 11 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a3615361905150213120 box30300_8_gram60_run32_eq (box30300_8_gram60_run64_eq))

def box30300_8_gram60 : Tree 12 := .close 75 0x32103298319893b7b3a7a395b3855362973232105398319893b7b3a797329761a36193617130321063a893b7b3a77096b385316572a4a6b176a1a36174b953a872b697b571a5a1957465b265a361536190515021312075bab5985398b298216561949864a9549654a2549254815460525042a6b1ba61936196514051a94150218265426581652165b1948564a654a154915461544251
private theorem box30300_8_gram60_checked : box30300_8_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram60_run (by decide +kernel)

def box30300_8_gram58 : Tree 12 := .split 8 0xa361936193b8b3613120746521656154 4 5 (97339254233611) box30300_8_gram59 box30300_8_gram60
private theorem box30300_8_gram58_checked : box30300_8_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram58_run box30300_8_gram58_left_eq box30300_8_gram58_right_eq box30300_8_gram59_checked box30300_8_gram60_checked

private def box30300_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram57_right.bind (run row30300Orientation.signs 20 0xa94293b842b6b265a265b594b8649864a6b1b36131208196b286b4658265b16521658564a6549654))).map Grid.toRows)
private def box30300_8_gram61_run0 : Option (Grid 12) := box30300_8_gram61_run0Rows.map Grid.ofRows
private theorem box30300_8_gram61_run0_eq : (box30300_8_gram57_right.bind (run row30300Orientation.signs 20 0xa94293b842b6b265a265b594b8649864a6b1b36131208196b286b4658265b16521658564a6549654)) = box30300_8_gram61_run0 := by decide +kernel

private theorem box30300_8_gram61_run : box30300_8_gram57_right.bind (run row30300Orientation.signs 20 0xa94293b842b6b265a265b594b8649864a6b1b36131208196b286b4658265b16521658564a6549654) = box30300_8_gram61_run0 :=
  box30300_8_gram61_run0_eq

private def box30300_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram61_run0 0 0 4 5 (97339254233611) false).map Grid.toRows)
private def box30300_8_gram61_left : Option (Grid 12) := box30300_8_gram61_leftRows.map Grid.ofRows
private theorem box30300_8_gram61_left_eq : splitChild? row30300Orientation.signs box30300_8_gram61_run0 0 0 4 5 (97339254233611) false = box30300_8_gram61_left := by decide +kernel

private def box30300_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram61_run0 0 0 4 5 (97339254233611) true).map Grid.toRows)
private def box30300_8_gram61_right : Option (Grid 12) := box30300_8_gram61_rightRows.map Grid.ofRows
private theorem box30300_8_gram61_right_eq : splitChild? row30300Orientation.signs box30300_8_gram61_run0 0 0 4 5 (97339254233611) true = box30300_8_gram61_right := by decide +kernel

private def box30300_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram61_left.bind (run row30300Orientation.signs 29 0x936163a871a5746575a4a361312075ba63a87465216575a461848154a6b1ba61a3613120a19574652165b594b19461848564a954965491548154))).map Grid.toRows)
private def box30300_8_gram62_run0 : Option (Grid 12) := box30300_8_gram62_run0Rows.map Grid.ofRows
private theorem box30300_8_gram62_run0_eq : (box30300_8_gram61_left.bind (run row30300Orientation.signs 29 0x936163a871a5746575a4a361312075ba63a87465216575a461848154a6b1ba61a3613120a19574652165b594b19461848564a954965491548154)) = box30300_8_gram62_run0 := by decide +kernel

private theorem box30300_8_gram62_run : box30300_8_gram61_left.bind (run row30300Orientation.signs 29 0x936163a871a5746575a4a361312075ba63a87465216575a461848154a6b1ba61a3613120a19574652165b594b19461848564a954965491548154) = box30300_8_gram62_run0 :=
  box30300_8_gram62_run0_eq

private def box30300_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram62_run0 0 0 5 6 (100891529602824) false).map Grid.toRows)
private def box30300_8_gram62_left : Option (Grid 12) := box30300_8_gram62_leftRows.map Grid.ofRows
private theorem box30300_8_gram62_left_eq : splitChild? row30300Orientation.signs box30300_8_gram62_run0 0 0 5 6 (100891529602824) false = box30300_8_gram62_left := by decide +kernel

private def box30300_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram62_run0 0 0 5 6 (100891529602824) true).map Grid.toRows)
private def box30300_8_gram62_right : Option (Grid 12) := box30300_8_gram62_rightRows.map Grid.ofRows
private theorem box30300_8_gram62_right_eq : splitChild? row30300Orientation.signs box30300_8_gram62_run0 0 0 5 6 (100891529602824) true = box30300_8_gram62_right := by decide +kernel

private def box30300_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram62_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316575a492548154a3615361312075ba53a8b5985398a685b865746582654265216575a49864856496546154))).map Grid.toRows)
private def box30300_8_gram63_run0 : Option (Grid 12) := box30300_8_gram63_run0Rows.map Grid.ofRows
private theorem box30300_8_gram63_run0_eq : (box30300_8_gram62_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316575a492548154a3615361312075ba53a8b5985398a685b865746582654265216575a49864856496546154)) = box30300_8_gram63_run0 := by decide +kernel

private theorem box30300_8_gram63_run : box30300_8_gram62_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316575a492548154a3615361312075ba53a8b5985398a685b865746582654265216575a49864856496546154) = box30300_8_gram63_run0 :=
  box30300_8_gram63_run0_eq

def box30300_8_gram63 : Tree 12 := .close 32 0x93212130312032103298319893b7b3a797b5b385316575a492548154a3615361312075ba53a8b5985398a685b865746582654265216575a49864856496546154
private theorem box30300_8_gram63_checked : box30300_8_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram63_run (by decide +kernel)

private def box30300_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram62_right.bind (run row30300Orientation.signs 32 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5b265216575a4b594b19461849854815470636052a6b176a1b3619061506190515021316075ba63a8b586b46574658265b16521658564a6549654615460525061))).map Grid.toRows)
private def box30300_8_gram64_run0 : Option (Grid 12) := box30300_8_gram64_run0Rows.map Grid.ofRows
private theorem box30300_8_gram64_run0_eq : (box30300_8_gram62_right.bind (run row30300Orientation.signs 32 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5b265216575a4b594b19461849854815470636052a6b176a1b3619061506190515021316075ba63a8b586b46574658265b16521658564a6549654615460525061)) = box30300_8_gram64_run0 := by decide +kernel

private def box30300_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram64_run0.bind (run row30300Orientation.signs 23 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5))).map Grid.toRows)
private def box30300_8_gram64_run32 : Option (Grid 12) := box30300_8_gram64_run32Rows.map Grid.ofRows
private theorem box30300_8_gram64_run32_eq : (box30300_8_gram64_run0.bind (run row30300Orientation.signs 23 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5)) = box30300_8_gram64_run32 := by decide +kernel

private theorem box30300_8_gram64_run : box30300_8_gram62_right.bind (run row30300Orientation.signs 55 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5b265216575a4b594b19461849854815470636052a6b176a1b3619061506190515021316075ba63a8b586b46574658265b16521658564a6549654615460525061) = box30300_8_gram64_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5b265216575a4b594b19461849854815470636052a6b176a1b3619061506190515021316075ba63a8b586b46574658265b16521658564a6549654615460525061 box30300_8_gram64_run0_eq (box30300_8_gram64_run32_eq)

def box30300_8_gram64 : Tree 12 := .close 55 0x9321213031203210329893b73196b3769254976376a1b36193619760316096b863a893b742b67096b37697b571a5b265216575a4b594b19461849854815470636052a6b176a1b3619061506190515021316075ba63a8b586b46574658265b16521658564a6549654615460525061
private theorem box30300_8_gram64_checked : box30300_8_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram64_run (by decide +kernel)

def box30300_8_gram62 : Tree 12 := .split 29 0x936163a871a5746575a4a361312075ba63a87465216575a461848154a6b1ba61a3613120a19574652165b594b19461848564a954965491548154 5 6 (100891529602824) box30300_8_gram63 box30300_8_gram64
private theorem box30300_8_gram62_checked : box30300_8_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram62_run box30300_8_gram62_left_eq box30300_8_gram62_right_eq box30300_8_gram63_checked box30300_8_gram64_checked

private def box30300_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram61_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265216575a4b594b194618498548154a6b176a1ba61b361a3619361a941312075ba71a5a195ba65b465746582652165b594b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_8_gram65_run0 : Option (Grid 12) := box30300_8_gram65_run0Rows.map Grid.ofRows
private theorem box30300_8_gram65_run0_eq : (box30300_8_gram61_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265216575a4b594b194618498548154a6b176a1ba61b361a3619361a941312075ba71a5a195ba65b465746582652165b594b19461848564a954a654965491548154)) = box30300_8_gram65_run0 := by decide +kernel

private def box30300_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram65_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265))).map Grid.toRows)
private def box30300_8_gram65_run32 : Option (Grid 12) := box30300_8_gram65_run32Rows.map Grid.ofRows
private theorem box30300_8_gram65_run32_eq : (box30300_8_gram65_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265)) = box30300_8_gram65_run32 := by decide +kernel

private def box30300_8_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram65_run32.bind (run row30300Orientation.signs 2 0x93b7b3a7))).map Grid.toRows)
private def box30300_8_gram65_run64 : Option (Grid 12) := box30300_8_gram65_run64Rows.map Grid.ofRows
private theorem box30300_8_gram65_run64_eq : (box30300_8_gram65_run32.bind (run row30300Orientation.signs 2 0x93b7b3a7)) = box30300_8_gram65_run64 := by decide +kernel

private theorem box30300_8_gram65_run : box30300_8_gram61_right.bind (run row30300Orientation.signs 66 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265216575a4b594b194618498548154a6b176a1ba61b361a3619361a941312075ba71a5a195ba65b465746582652165b594b19461848564a954a654965491548154) = box30300_8_gram65_run64 :=
  run_from_eq row30300Orientation.signs 32 34 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265216575a4b594b194618498548154a6b176a1ba61b361a3619361a941312075ba71a5a195ba65b465746582652165b594b19461848564a954a654965491548154 box30300_8_gram65_run0_eq (run_from_eq row30300Orientation.signs 32 2 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265 box30300_8_gram65_run32_eq (box30300_8_gram65_run64_eq))

def box30300_8_gram65 : Tree 12 := .close 66 0x93b7b3a7a395b3855364935497634392438253625361321063a8319893b73196b37697b575a49254a6b176a1b361312075ba63a893b742b6b37697b571a5a1957465b265216575a4b594b194618498548154a6b176a1ba61b361a3619361a941312075ba71a5a195ba65b465746582652165b594b19461848564a954a654965491548154
private theorem box30300_8_gram65_checked : box30300_8_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram65_run (by decide +kernel)

def box30300_8_gram61 : Tree 12 := .split 20 0xa94293b842b6b265a265b594b8649864a6b1b36131208196b286b4658265b16521658564a6549654 4 5 (97339254233611) box30300_8_gram62 box30300_8_gram65
private theorem box30300_8_gram61_checked : box30300_8_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram61_run box30300_8_gram61_left_eq box30300_8_gram61_right_eq box30300_8_gram62_checked box30300_8_gram65_checked

def box30300_8_gram57 : Tree 12 := .split 4 0xb194219496549154 5 6 (95647496589175) box30300_8_gram58 box30300_8_gram61
private theorem box30300_8_gram57_checked : box30300_8_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram57_run box30300_8_gram57_left_eq box30300_8_gram57_right_eq box30300_8_gram58_checked box30300_8_gram61_checked

private def box30300_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram56_right.bind (run row30300Orientation.signs 29 0x93b8746575a46184a6b18196a1b5746575a4ba61746575a4b594b19461848196b286b4657465826521948564a954a6549654a254915481545042))).map Grid.toRows)
private def box30300_8_gram66_run0 : Option (Grid 12) := box30300_8_gram66_run0Rows.map Grid.ofRows
private theorem box30300_8_gram66_run0_eq : (box30300_8_gram56_right.bind (run row30300Orientation.signs 29 0x93b8746575a46184a6b18196a1b5746575a4ba61746575a4b594b19461848196b286b4657465826521948564a954a6549654a254915481545042)) = box30300_8_gram66_run0 := by decide +kernel

private theorem box30300_8_gram66_run : box30300_8_gram56_right.bind (run row30300Orientation.signs 29 0x93b8746575a46184a6b18196a1b5746575a4ba61746575a4b594b19461848196b286b4657465826521948564a954a6549654a254915481545042) = box30300_8_gram66_run0 :=
  box30300_8_gram66_run0_eq

private def box30300_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram66_run0 0 0 5 6 (95647496589175) false).map Grid.toRows)
private def box30300_8_gram66_left : Option (Grid 12) := box30300_8_gram66_leftRows.map Grid.ofRows
private theorem box30300_8_gram66_left_eq : splitChild? row30300Orientation.signs box30300_8_gram66_run0 0 0 5 6 (95647496589175) false = box30300_8_gram66_left := by decide +kernel

private def box30300_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram66_run0 0 0 5 6 (95647496589175) true).map Grid.toRows)
private def box30300_8_gram66_right : Option (Grid 12) := box30300_8_gram66_rightRows.map Grid.ofRows
private theorem box30300_8_gram66_right_eq : splitChild? row30300Orientation.signs box30300_8_gram66_run0 0 0 5 6 (95647496589175) true = box30300_8_gram66_right := by decide +kernel

private def box30300_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram66_left.bind (run row30300Orientation.signs 30 0xa94275ba63a8a1957465a26575a4a942a6b1ba61a361a1957465a26575a4a942a6b131207465a265216575a461849254815442b67465b26575a48564))).map Grid.toRows)
private def box30300_8_gram67_run0 : Option (Grid 12) := box30300_8_gram67_run0Rows.map Grid.ofRows
private theorem box30300_8_gram67_run0_eq : (box30300_8_gram66_left.bind (run row30300Orientation.signs 30 0xa94275ba63a8a1957465a26575a4a942a6b1ba61a361a1957465a26575a4a942a6b131207465a265216575a461849254815442b67465b26575a48564)) = box30300_8_gram67_run0 := by decide +kernel

private theorem box30300_8_gram67_run : box30300_8_gram66_left.bind (run row30300Orientation.signs 30 0xa94275ba63a8a1957465a26575a4a942a6b1ba61a361a1957465a26575a4a942a6b131207465a265216575a461849254815442b67465b26575a48564) = box30300_8_gram67_run0 :=
  box30300_8_gram67_run0_eq

private def box30300_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram67_run0 0 0 4 5 (108894364977537) false).map Grid.toRows)
private def box30300_8_gram67_left : Option (Grid 12) := box30300_8_gram67_leftRows.map Grid.ofRows
private theorem box30300_8_gram67_left_eq : splitChild? row30300Orientation.signs box30300_8_gram67_run0 0 0 4 5 (108894364977537) false = box30300_8_gram67_left := by decide +kernel

private def box30300_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram67_run0 0 0 4 5 (108894364977537) true).map Grid.toRows)
private def box30300_8_gram67_right : Option (Grid 12) := box30300_8_gram67_rightRows.map Grid.ofRows
private theorem box30300_8_gram67_right_eq : splitChild? row30300Orientation.signs box30300_8_gram67_run0 0 0 4 5 (108894364977537) true = box30300_8_gram67_right := by decide +kernel

private def box30300_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram67_left.bind (run row30300Orientation.signs 32 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a4219461849854925481545342a6b176a1ba61b361a361a941312075ba63a872b642b671a5a195b8657465b2658265216575a4b594b19461848564a954965491548154a361))).map Grid.toRows)
private def box30300_8_gram68_run0 : Option (Grid 12) := box30300_8_gram68_run0Rows.map Grid.ofRows
private theorem box30300_8_gram68_run0_eq : (box30300_8_gram67_left.bind (run row30300Orientation.signs 32 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a4219461849854925481545342a6b176a1ba61b361a361a941312075ba63a872b642b671a5a195b8657465b2658265216575a4b594b19461848564a954965491548154a361)) = box30300_8_gram68_run0 := by decide +kernel

private def box30300_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram68_run0.bind (run row30300Orientation.signs 32 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a421946184))).map Grid.toRows)
private def box30300_8_gram68_run32 : Option (Grid 12) := box30300_8_gram68_run32Rows.map Grid.ofRows
private theorem box30300_8_gram68_run32_eq : (box30300_8_gram68_run0.bind (run row30300Orientation.signs 32 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a421946184)) = box30300_8_gram68_run32 := by decide +kernel

private def box30300_8_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram68_run32.bind (run row30300Orientation.signs 22 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b1))).map Grid.toRows)
private def box30300_8_gram68_run64 : Option (Grid 12) := box30300_8_gram68_run64Rows.map Grid.ofRows
private theorem box30300_8_gram68_run64_eq : (box30300_8_gram68_run32.bind (run row30300Orientation.signs 22 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b1)) = box30300_8_gram68_run64 := by decide +kernel

private theorem box30300_8_gram68_run : box30300_8_gram67_left.bind (run row30300Orientation.signs 86 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a4219461849854925481545342a6b176a1ba61b361a361a941312075ba63a872b642b671a5a195b8657465b2658265216575a4b594b19461848564a954965491548154a361) = box30300_8_gram68_run64 :=
  run_from_eq row30300Orientation.signs 32 54 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a4219461849854925481545342a6b176a1ba61b361a361a941312075ba63a872b642b671a5a195b8657465b2658265216575a4b594b19461848564a954965491548154a361 box30300_8_gram68_run0_eq (run_from_eq row30300Orientation.signs 32 22 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a421946184 box30300_8_gram68_run32_eq (box30300_8_gram68_run64_eq))

def box30300_8_gram68 : Tree 12 := .close 86 0x63212130312032103298319893b7b3a7a395b38597639382536297329632321063a893b73196b3769732a6b176a1b3619361321063a893b73196b37671a5a19572a4a6b176a19761b361a941312075ba74b996b863a893b7b37697b571a5a1957465216575a471a4219461849854925481545342a6b176a1ba61b361a361a941312075ba63a872b642b671a5a195b8657465b2658265216575a4b594b19461848564a954965491548154a361
private theorem box30300_8_gram68_checked : box30300_8_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram68_run (by decide +kernel)

private def box30300_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram67_right.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b73196b37697b59285216575a4b594618498548154534276a1b3619361312075ba63a893b7b376a37697b576a571a5a195b46574658265b165216575a4b594b194619461848564a954a654965491548154b361))).map Grid.toRows)
private def box30300_8_gram69_run0 : Option (Grid 12) := box30300_8_gram69_run0Rows.map Grid.ofRows
private theorem box30300_8_gram69_run0_eq : (box30300_8_gram67_right.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b73196b37697b59285216575a4b594618498548154534276a1b3619361312075ba63a893b7b376a37697b576a571a5a195b46574658265b165216575a4b594b194619461848564a954a654965491548154b361)) = box30300_8_gram69_run0 := by decide +kernel

private def box30300_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram69_run0.bind (run row30300Orientation.signs 17 0x532121303120321053983298319893b73196b37697b59285216575a4b59461849854))).map Grid.toRows)
private def box30300_8_gram69_run32 : Option (Grid 12) := box30300_8_gram69_run32Rows.map Grid.ofRows
private theorem box30300_8_gram69_run32_eq : (box30300_8_gram69_run0.bind (run row30300Orientation.signs 17 0x532121303120321053983298319893b73196b37697b59285216575a4b59461849854)) = box30300_8_gram69_run32 := by decide +kernel

private theorem box30300_8_gram69_run : box30300_8_gram67_right.bind (run row30300Orientation.signs 49 0x532121303120321053983298319893b73196b37697b59285216575a4b594618498548154534276a1b3619361312075ba63a893b7b376a37697b576a571a5a195b46574658265b165216575a4b594b194619461848564a954a654965491548154b361) = box30300_8_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x532121303120321053983298319893b73196b37697b59285216575a4b594618498548154534276a1b3619361312075ba63a893b7b376a37697b576a571a5a195b46574658265b165216575a4b594b194619461848564a954a654965491548154b361 box30300_8_gram69_run0_eq (box30300_8_gram69_run32_eq)

def box30300_8_gram69 : Tree 12 := .close 49 0x532121303120321053983298319893b73196b37697b59285216575a4b594618498548154534276a1b3619361312075ba63a893b7b376a37697b576a571a5a195b46574658265b165216575a4b594b194619461848564a954a654965491548154b361
private theorem box30300_8_gram69_checked : box30300_8_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram69_run (by decide +kernel)

def box30300_8_gram67 : Tree 12 := .split 30 0xa94275ba63a8a1957465a26575a4a942a6b1ba61a361a1957465a26575a4a942a6b131207465a265216575a461849254815442b67465b26575a48564 4 5 (108894364977537) box30300_8_gram68 box30300_8_gram69
private theorem box30300_8_gram67_checked : box30300_8_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram67_run box30300_8_gram67_left_eq box30300_8_gram67_right_eq box30300_8_gram68_checked box30300_8_gram69_checked

private def box30300_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram66_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594b1946184a95498548154ba61a961b36193613160312075ba96b863a8ba86b586a376a1b5a985b865b46574658265b165216575a49864b5648564a65496546052))).map Grid.toRows)
private def box30300_8_gram70_run0 : Option (Grid 12) := box30300_8_gram70_run0Rows.map Grid.ofRows
private theorem box30300_8_gram70_run0_eq : (box30300_8_gram66_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594b1946184a95498548154ba61a961b36193613160312075ba96b863a8ba86b586a376a1b5a985b865b46574658265b165216575a49864b5648564a65496546052)) = box30300_8_gram70_run0 := by decide +kernel

private def box30300_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram70_run0.bind (run row30300Orientation.signs 17 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594))).map Grid.toRows)
private def box30300_8_gram70_run32 : Option (Grid 12) := box30300_8_gram70_run32Rows.map Grid.ofRows
private theorem box30300_8_gram70_run32_eq : (box30300_8_gram70_run0.bind (run row30300Orientation.signs 17 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594)) = box30300_8_gram70_run32 := by decide +kernel

private theorem box30300_8_gram70_run : box30300_8_gram66_right.bind (run row30300Orientation.signs 49 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594b1946184a95498548154ba61a961b36193613160312075ba96b863a8ba86b586a376a1b5a985b865b46574658265b165216575a49864b5648564a65496546052) = box30300_8_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594b1946184a95498548154ba61a961b36193613160312075ba96b863a8ba86b586a376a1b5a985b865b46574658265b165216575a49864b5648564a65496546052 box30300_8_gram70_run0_eq (box30300_8_gram70_run32_eq)

def box30300_8_gram70 : Tree 12 := .close 49 0x32103298319893b731a77196b37697b5a1b576a571a5a19592857165216575a4b594b1946184a95498548154ba61a961b36193613160312075ba96b863a8ba86b586a376a1b5a985b865b46574658265b165216575a49864b5648564a65496546052
private theorem box30300_8_gram70_checked : box30300_8_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram70_run (by decide +kernel)

def box30300_8_gram66 : Tree 12 := .split 29 0x93b8746575a46184a6b18196a1b5746575a4ba61746575a4b594b19461848196b286b4657465826521948564a954a6549654a254915481545042 5 6 (95647496589175) box30300_8_gram67 box30300_8_gram70
private theorem box30300_8_gram66_checked : box30300_8_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram66_run box30300_8_gram66_left_eq box30300_8_gram66_right_eq box30300_8_gram67_checked box30300_8_gram70_checked

def box30300_8_gram56 : Tree 12 := .split 1 0xb465 4 5 (103116809605574) box30300_8_gram57 box30300_8_gram66
theorem box30300_8_gram56_checked : box30300_8_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram56_run box30300_8_gram56_left_eq box30300_8_gram56_right_eq box30300_8_gram57_checked box30300_8_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
