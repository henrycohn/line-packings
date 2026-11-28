module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram78_left.bind (run row27919Orientation.signs 11 0x50213210975321303210213032102130547182713271))).map Grid.toRows)
private def box27919_8_gram79_run0 : Option (Grid 12) := box27919_8_gram79_run0Rows.map Grid.ofRows
private theorem box27919_8_gram79_run0_eq : (box27919_8_gram78_left.bind (run row27919Orientation.signs 11 0x50213210975321303210213032102130547182713271)) = box27919_8_gram79_run0 := by decide +kernel

private theorem box27919_8_gram79_run : box27919_8_gram78_left.bind (run row27919Orientation.signs 11 0x50213210975321303210213032102130547182713271) = box27919_8_gram79_run0 :=
  box27919_8_gram79_run0_eq

private def box27919_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram79_run0 0 0 3 7 (91561698861648) false).map Grid.toRows)
private def box27919_8_gram79_left : Option (Grid 12) := box27919_8_gram79_leftRows.map Grid.ofRows
private theorem box27919_8_gram79_left_eq : splitChild? row27919Orientation.signs box27919_8_gram79_run0 0 0 3 7 (91561698861648) false = box27919_8_gram79_left := by decide +kernel

private def box27919_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram79_run0 0 0 3 7 (91561698861648) true).map Grid.toRows)
private def box27919_8_gram79_right : Option (Grid 12) := box27919_8_gram79_rightRows.map Grid.ofRows
private theorem box27919_8_gram79_right_eq : splitChild? row27919Orientation.signs box27919_8_gram79_run0 0 0 3 7 (91561698861648) true = box27919_8_gram79_right := by decide +kernel

private def box27919_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram79_left.bind (run row27919Orientation.signs 3 0x852143509783))).map Grid.toRows)
private def box27919_8_gram80_run0 : Option (Grid 12) := box27919_8_gram80_run0Rows.map Grid.ofRows
private theorem box27919_8_gram80_run0_eq : (box27919_8_gram79_left.bind (run row27919Orientation.signs 3 0x852143509783)) = box27919_8_gram80_run0 := by decide +kernel

private theorem box27919_8_gram80_run : box27919_8_gram79_left.bind (run row27919Orientation.signs 3 0x852143509783) = box27919_8_gram80_run0 :=
  box27919_8_gram80_run0_eq

private def box27919_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram80_run0 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27919_8_gram80_left : Option (Grid 12) := box27919_8_gram80_leftRows.map Grid.ofRows
private theorem box27919_8_gram80_left_eq : splitChild? row27919Orientation.signs box27919_8_gram80_run0 0 0 1 7 (-103116809605574) false = box27919_8_gram80_left := by decide +kernel

private def box27919_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram80_run0 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27919_8_gram80_right : Option (Grid 12) := box27919_8_gram80_rightRows.map Grid.ofRows
private theorem box27919_8_gram80_right_eq : splitChild? row27919Orientation.signs box27919_8_gram80_run0 0 0 1 7 (-103116809605574) true = box27919_8_gram80_right := by decide +kernel

private def box27919_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram80_left.bind (run row27919Orientation.signs 32 0x213032109683987397535321502121306320321081327032527198702130321097839753905350436352605280327032532150219870435021303210b175827321739073807350437032b781547143718271527132717031))).map Grid.toRows)
private def box27919_8_gram81_run0 : Option (Grid 12) := box27919_8_gram81_run0Rows.map Grid.ofRows
private theorem box27919_8_gram81_run0_eq : (box27919_8_gram80_left.bind (run row27919Orientation.signs 32 0x213032109683987397535321502121306320321081327032527198702130321097839753905350436352605280327032532150219870435021303210b175827321739073807350437032b781547143718271527132717031)) = box27919_8_gram81_run0 := by decide +kernel

private def box27919_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram81_run0.bind (run row27919Orientation.signs 12 0x213032109683987397535321502121306320321081327032))).map Grid.toRows)
private def box27919_8_gram81_run32 : Option (Grid 12) := box27919_8_gram81_run32Rows.map Grid.ofRows
private theorem box27919_8_gram81_run32_eq : (box27919_8_gram81_run0.bind (run row27919Orientation.signs 12 0x213032109683987397535321502121306320321081327032)) = box27919_8_gram81_run32 := by decide +kernel

private theorem box27919_8_gram81_run : box27919_8_gram80_left.bind (run row27919Orientation.signs 44 0x213032109683987397535321502121306320321081327032527198702130321097839753905350436352605280327032532150219870435021303210b175827321739073807350437032b781547143718271527132717031) = box27919_8_gram81_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x213032109683987397535321502121306320321081327032527198702130321097839753905350436352605280327032532150219870435021303210b175827321739073807350437032b781547143718271527132717031 box27919_8_gram81_run0_eq (box27919_8_gram81_run32_eq)

private def box27919_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram81_run32 0 0 3 7 (80006588117722) false).map Grid.toRows)
private def box27919_8_gram81_left : Option (Grid 12) := box27919_8_gram81_leftRows.map Grid.ofRows
private theorem box27919_8_gram81_left_eq : splitChild? row27919Orientation.signs box27919_8_gram81_run32 0 0 3 7 (80006588117722) false = box27919_8_gram81_left := by decide +kernel

private def box27919_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram81_run32 0 0 3 7 (80006588117722) true).map Grid.toRows)
private def box27919_8_gram81_right : Option (Grid 12) := box27919_8_gram81_rightRows.map Grid.ofRows
private theorem box27919_8_gram81_right_eq : splitChild? row27919Orientation.signs box27919_8_gram81_run32 0 0 3 7 (80006588117722) true = box27919_8_gram81_right := by decide +kernel

private def box27919_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram81_left.bind (run row27919Orientation.signs 32 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b785967385737632b281b321532163b9b175965365b2632063b9b3875287b785b781b2818541b321b15260527642b28184714251403185738273817380735073437185417031))).map Grid.toRows)
private def box27919_8_gram82_run0 : Option (Grid 12) := box27919_8_gram82_run0Rows.map Grid.ofRows
private theorem box27919_8_gram82_run0_eq : (box27919_8_gram81_left.bind (run row27919Orientation.signs 32 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b785967385737632b281b321532163b9b175965365b2632063b9b3875287b785b781b2818541b321b15260527642b28184714251403185738273817380735073437185417031)) = box27919_8_gram82_run0 := by decide +kernel

private def box27919_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram82_run0.bind (run row27919Orientation.signs 32 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b78596738573))).map Grid.toRows)
private def box27919_8_gram82_run32 : Option (Grid 12) := box27919_8_gram82_run32Rows.map Grid.ofRows
private theorem box27919_8_gram82_run32_eq : (box27919_8_gram82_run0.bind (run row27919Orientation.signs 32 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b78596738573)) = box27919_8_gram82_run32 := by decide +kernel

private def box27919_8_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram82_run32.bind (run row27919Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box27919_8_gram82_run64 : Option (Grid 12) := box27919_8_gram82_run64Rows.map Grid.ofRows
private theorem box27919_8_gram82_run64_eq : (box27919_8_gram82_run32.bind (run row27919Orientation.signs 1 0x64a9)) = box27919_8_gram82_run64 := by decide +kernel

private theorem box27919_8_gram82_run : box27919_8_gram81_left.bind (run row27919Orientation.signs 65 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b785967385737632b281b321532163b9b175965365b2632063b9b3875287b785b781b2818541b321b15260527642b28184714251403185738273817380735073437185417031) = box27919_8_gram82_run64 :=
  run_from_eq row27919Orientation.signs 32 33 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b785967385737632b281b321532163b9b175965365b2632063b9b3875287b785b781b2818541b321b15260527642b28184714251403185738273817380735073437185417031 box27919_8_gram82_run0_eq (run_from_eq row27919Orientation.signs 32 1 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b78596738573 box27919_8_gram82_run32_eq (box27919_8_gram82_run64_eq))

private def box27919_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram82_run64 0 0 1 7 (-108894364977537) false).map Grid.toRows)
private def box27919_8_gram82_left : Option (Grid 12) := box27919_8_gram82_leftRows.map Grid.ofRows
private theorem box27919_8_gram82_left_eq : splitChild? row27919Orientation.signs box27919_8_gram82_run64 0 0 1 7 (-108894364977537) false = box27919_8_gram82_left := by decide +kernel

private def box27919_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram82_run64 0 0 1 7 (-108894364977537) true).map Grid.toRows)
private def box27919_8_gram82_right : Option (Grid 12) := box27919_8_gram82_rightRows.map Grid.ofRows
private theorem box27919_8_gram82_right_eq : splitChild? row27919Orientation.signs box27919_8_gram82_run64 0 0 1 7 (-108894364977537) true = box27919_8_gram82_right := by decide +kernel

private def box27919_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram82_left.bind (run row27919Orientation.signs 32 0x92a4a26494536453925365b26482b28184714251862153216180435021306320321063b9b3875287b175618460848273617321738073507381328032b78154714371827132717031))).map Grid.toRows)
private def box27919_8_gram83_run0 : Option (Grid 12) := box27919_8_gram83_run0Rows.map Grid.ofRows
private theorem box27919_8_gram83_run0_eq : (box27919_8_gram82_left.bind (run row27919Orientation.signs 32 0x92a4a26494536453925365b26482b28184714251862153216180435021306320321063b9b3875287b175618460848273617321738073507381328032b78154714371827132717031)) = box27919_8_gram83_run0 := by decide +kernel

private def box27919_8_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram83_run0.bind (run row27919Orientation.signs 4 0x92a4a26494536453))).map Grid.toRows)
private def box27919_8_gram83_run32 : Option (Grid 12) := box27919_8_gram83_run32Rows.map Grid.ofRows
private theorem box27919_8_gram83_run32_eq : (box27919_8_gram83_run0.bind (run row27919Orientation.signs 4 0x92a4a26494536453)) = box27919_8_gram83_run32 := by decide +kernel

private theorem box27919_8_gram83_run : box27919_8_gram82_left.bind (run row27919Orientation.signs 36 0x92a4a26494536453925365b26482b28184714251862153216180435021306320321063b9b3875287b175618460848273617321738073507381328032b78154714371827132717031) = box27919_8_gram83_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x92a4a26494536453925365b26482b28184714251862153216180435021306320321063b9b3875287b175618460848273617321738073507381328032b78154714371827132717031 box27919_8_gram83_run0_eq (box27919_8_gram83_run32_eq)

def box27919_8_gram83 : Tree 12 := .close 36 0x92a4a26494536453925365b26482b28184714251862153216180435021306320321063b9b3875287b175618460848273617321738073507381328032b78154714371827132717031
private theorem box27919_8_gram83_checked : box27919_8_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram83_run (by decide +kernel)

private def box27919_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram82_right.bind (run row27919Orientation.signs 6 0x21b66182b281618481738471))).map Grid.toRows)
private def box27919_8_gram84_run0 : Option (Grid 12) := box27919_8_gram84_run0Rows.map Grid.ofRows
private theorem box27919_8_gram84_run0_eq : (box27919_8_gram82_right.bind (run row27919Orientation.signs 6 0x21b66182b281618481738471)) = box27919_8_gram84_run0 := by decide +kernel

private theorem box27919_8_gram84_run : box27919_8_gram82_right.bind (run row27919Orientation.signs 6 0x21b66182b281618481738471) = box27919_8_gram84_run0 :=
  box27919_8_gram84_run0_eq

def box27919_8_gram84 : Tree 12 := .close 6 0x21b66182b281618481738471
private theorem box27919_8_gram84_checked : box27919_8_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram82_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram84_run (by decide +kernel)

def box27919_8_gram82 : Tree 12 := .split 65 0x64a99620608464a992b6b281962092b6b1756084b781b281962064a992b69450962090736073507397539253b15261527632532163b9b387528792b6b785967385737632b281b321532163b9b175965365b2632063b9b3875287b785b781b2818541b321b15260527642b28184714251403185738273817380735073437185417031 1 7 (-108894364977537) box27919_8_gram83 box27919_8_gram84
private theorem box27919_8_gram82_checked : box27919_8_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram82_run box27919_8_gram82_left_eq box27919_8_gram82_right_eq box27919_8_gram83_checked box27919_8_gram84_checked

private def box27919_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram81_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_8_gram85_run0 : Option (Grid 12) := box27919_8_gram85_run0Rows.map Grid.ofRows
private theorem box27919_8_gram85_run0_eq : (box27919_8_gram81_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_8_gram85_run0 := by decide +kernel

private theorem box27919_8_gram85_run : box27919_8_gram81_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_8_gram85_run0 :=
  box27919_8_gram85_run0_eq

def box27919_8_gram85 : Tree 12 := .close 3 0x321021733271
private theorem box27919_8_gram85_checked : box27919_8_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram85_run (by decide +kernel)

def box27919_8_gram81 : Tree 12 := .split 44 0x213032109683987397535321502121306320321081327032527198702130321097839753905350436352605280327032532150219870435021303210b175827321739073807350437032b781547143718271527132717031 3 7 (80006588117722) box27919_8_gram82 box27919_8_gram85
private theorem box27919_8_gram81_checked : box27919_8_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram81_run box27919_8_gram81_left_eq box27919_8_gram81_right_eq box27919_8_gram82_checked box27919_8_gram85_checked

private def box27919_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram80_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_8_gram86_run0 : Option (Grid 12) := box27919_8_gram86_run0Rows.map Grid.ofRows
private theorem box27919_8_gram86_run0_eq : (box27919_8_gram80_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_8_gram86_run0 := by decide +kernel

private theorem box27919_8_gram86_run : box27919_8_gram80_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_8_gram86_run0 :=
  box27919_8_gram86_run0_eq

private def box27919_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram86_run0 0 0 3 7 (80006588117722) false).map Grid.toRows)
private def box27919_8_gram86_left : Option (Grid 12) := box27919_8_gram86_leftRows.map Grid.ofRows
private theorem box27919_8_gram86_left_eq : splitChild? row27919Orientation.signs box27919_8_gram86_run0 0 0 3 7 (80006588117722) false = box27919_8_gram86_left := by decide +kernel

private def box27919_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram86_run0 0 0 3 7 (80006588117722) true).map Grid.toRows)
private def box27919_8_gram86_right : Option (Grid 12) := box27919_8_gram86_rightRows.map Grid.ofRows
private theorem box27919_8_gram86_right_eq : splitChild? row27919Orientation.signs box27919_8_gram86_run0 0 0 3 7 (80006588117722) true = box27919_8_gram86_right := by decide +kernel

private def box27919_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram86_left.bind (run row27919Orientation.signs 11 0x97835341987097838273527380739853537143717031))).map Grid.toRows)
private def box27919_8_gram87_run0 : Option (Grid 12) := box27919_8_gram87_run0Rows.map Grid.ofRows
private theorem box27919_8_gram87_run0_eq : (box27919_8_gram86_left.bind (run row27919Orientation.signs 11 0x97835341987097838273527380739853537143717031)) = box27919_8_gram87_run0 := by decide +kernel

private theorem box27919_8_gram87_run : box27919_8_gram86_left.bind (run row27919Orientation.signs 11 0x97835341987097838273527380739853537143717031) = box27919_8_gram87_run0 :=
  box27919_8_gram87_run0_eq

private def box27919_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram87_run0 0 0 1 7 (-97339254233611) false).map Grid.toRows)
private def box27919_8_gram87_left : Option (Grid 12) := box27919_8_gram87_leftRows.map Grid.ofRows
private theorem box27919_8_gram87_left_eq : splitChild? row27919Orientation.signs box27919_8_gram87_run0 0 0 1 7 (-97339254233611) false = box27919_8_gram87_left := by decide +kernel

private def box27919_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram87_run0 0 0 1 7 (-97339254233611) true).map Grid.toRows)
private def box27919_8_gram87_right : Option (Grid 12) := box27919_8_gram87_rightRows.map Grid.ofRows
private theorem box27919_8_gram87_right_eq : splitChild? row27919Orientation.signs box27919_8_gram87_run0 0 0 1 7 (-97339254233611) true = box27919_8_gram87_right := by decide +kernel

private def box27919_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram87_left.bind (run row27919Orientation.signs 32 0xa592a532a59092a5a3959253a053a543a06232105287a395a2956084857390739753a54385718471a5415341a04140312130a394a1949173817380739453925354714371827132717031))).map Grid.toRows)
private def box27919_8_gram88_run0 : Option (Grid 12) := box27919_8_gram88_run0Rows.map Grid.ofRows
private theorem box27919_8_gram88_run0_eq : (box27919_8_gram87_left.bind (run row27919Orientation.signs 32 0xa592a532a59092a5a3959253a053a543a06232105287a395a2956084857390739753a54385718471a5415341a04140312130a394a1949173817380739453925354714371827132717031)) = box27919_8_gram88_run0 := by decide +kernel

private def box27919_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram88_run0.bind (run row27919Orientation.signs 5 0xa592a532a59092a5a395))).map Grid.toRows)
private def box27919_8_gram88_run32 : Option (Grid 12) := box27919_8_gram88_run32Rows.map Grid.ofRows
private theorem box27919_8_gram88_run32_eq : (box27919_8_gram88_run0.bind (run row27919Orientation.signs 5 0xa592a532a59092a5a395)) = box27919_8_gram88_run32 := by decide +kernel

private theorem box27919_8_gram88_run : box27919_8_gram87_left.bind (run row27919Orientation.signs 37 0xa592a532a59092a5a3959253a053a543a06232105287a395a2956084857390739753a54385718471a5415341a04140312130a394a1949173817380739453925354714371827132717031) = box27919_8_gram88_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0xa592a532a59092a5a3959253a053a543a06232105287a395a2956084857390739753a54385718471a5415341a04140312130a394a1949173817380739453925354714371827132717031 box27919_8_gram88_run0_eq (box27919_8_gram88_run32_eq)

def box27919_8_gram88 : Tree 12 := .close 37 0xa592a532a59092a5a3959253a053a543a06232105287a395a2956084857390739753a54385718471a5415341a04140312130a394a1949173817380739453925354714371827132717031
private theorem box27919_8_gram88_checked : box27919_8_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram88_run (by decide +kernel)

private def box27919_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram87_right.bind (run row27919Orientation.signs 32 0x52a9a593a543a352a590a395a543a062a031a395a295a2539253a5435287a3946084a5748573a7918571847153414031a194917381739073975394535471537143717031))).map Grid.toRows)
private def box27919_8_gram89_run0 : Option (Grid 12) := box27919_8_gram89_run0Rows.map Grid.ofRows
private theorem box27919_8_gram89_run0_eq : (box27919_8_gram87_right.bind (run row27919Orientation.signs 32 0x52a9a593a543a352a590a395a543a062a031a395a295a2539253a5435287a3946084a5748573a7918571847153414031a194917381739073975394535471537143717031)) = box27919_8_gram89_run0 := by decide +kernel

private def box27919_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram89_run0.bind (run row27919Orientation.signs 2 0x52a9a593))).map Grid.toRows)
private def box27919_8_gram89_run32 : Option (Grid 12) := box27919_8_gram89_run32Rows.map Grid.ofRows
private theorem box27919_8_gram89_run32_eq : (box27919_8_gram89_run0.bind (run row27919Orientation.signs 2 0x52a9a593)) = box27919_8_gram89_run32 := by decide +kernel

private theorem box27919_8_gram89_run : box27919_8_gram87_right.bind (run row27919Orientation.signs 34 0x52a9a593a543a352a590a395a543a062a031a395a295a2539253a5435287a3946084a5748573a7918571847153414031a194917381739073975394535471537143717031) = box27919_8_gram89_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x52a9a593a543a352a590a395a543a062a031a395a295a2539253a5435287a3946084a5748573a7918571847153414031a194917381739073975394535471537143717031 box27919_8_gram89_run0_eq (box27919_8_gram89_run32_eq)

def box27919_8_gram89 : Tree 12 := .close 34 0x52a9a593a543a352a590a395a543a062a031a395a295a2539253a5435287a3946084a5748573a7918571847153414031a194917381739073975394535471537143717031
private theorem box27919_8_gram89_checked : box27919_8_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram89_run (by decide +kernel)

def box27919_8_gram87 : Tree 12 := .split 11 0x97835341987097838273527380739853537143717031 1 7 (-97339254233611) box27919_8_gram88 box27919_8_gram89
private theorem box27919_8_gram87_checked : box27919_8_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram87_run box27919_8_gram87_left_eq box27919_8_gram87_right_eq box27919_8_gram88_checked box27919_8_gram89_checked

private def box27919_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram86_right.bind (run row27919Orientation.signs 22 0x9283827350734251532121303210213032102130321021303210978340319870213080739753437132717031))).map Grid.toRows)
private def box27919_8_gram90_run0 : Option (Grid 12) := box27919_8_gram90_run0Rows.map Grid.ofRows
private theorem box27919_8_gram90_run0_eq : (box27919_8_gram86_right.bind (run row27919Orientation.signs 22 0x9283827350734251532121303210213032102130321021303210978340319870213080739753437132717031)) = box27919_8_gram90_run0 := by decide +kernel

private theorem box27919_8_gram90_run : box27919_8_gram86_right.bind (run row27919Orientation.signs 22 0x9283827350734251532121303210213032102130321021303210978340319870213080739753437132717031) = box27919_8_gram90_run0 :=
  box27919_8_gram90_run0_eq

private def box27919_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram90_run0 0 0 1 7 (-97339254233611) false).map Grid.toRows)
private def box27919_8_gram90_left : Option (Grid 12) := box27919_8_gram90_leftRows.map Grid.ofRows
private theorem box27919_8_gram90_left_eq : splitChild? row27919Orientation.signs box27919_8_gram90_run0 0 0 1 7 (-97339254233611) false = box27919_8_gram90_left := by decide +kernel

private def box27919_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram90_run0 0 0 1 7 (-97339254233611) true).map Grid.toRows)
private def box27919_8_gram90_right : Option (Grid 12) := box27919_8_gram90_rightRows.map Grid.ofRows
private theorem box27919_8_gram90_right_eq : splitChild? row27919Orientation.signs box27919_8_gram90_run0 0 0 1 7 (-97339254233611) true = box27919_8_gram90_right := by decide +kernel

private def box27919_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram90_left.bind (run row27919Orientation.signs 32 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a1949873617390739753965365b26352b152915261528132b2815271405153219670947021306320b17592838273917381739073605276427032b78154714371827152714271327150717031))).map Grid.toRows)
private def box27919_8_gram91_run0 : Option (Grid 12) := box27919_8_gram91_run0Rows.map Grid.ofRows
private theorem box27919_8_gram91_run0_eq : (box27919_8_gram90_left.bind (run row27919Orientation.signs 32 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a1949873617390739753965365b26352b152915261528132b2815271405153219670947021306320b17592838273917381739073605276427032b78154714371827152714271327150717031)) = box27919_8_gram91_run0 := by decide +kernel

private def box27919_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram91_run0.bind (run row27919Orientation.signs 32 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a19498736173907397539653))).map Grid.toRows)
private def box27919_8_gram91_run32 : Option (Grid 12) := box27919_8_gram91_run32Rows.map Grid.ofRows
private theorem box27919_8_gram91_run32_eq : (box27919_8_gram91_run0.bind (run row27919Orientation.signs 32 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a19498736173907397539653)) = box27919_8_gram91_run32 := by decide +kernel

private def box27919_8_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram91_run32.bind (run row27919Orientation.signs 3 0x95a2a592a542))).map Grid.toRows)
private def box27919_8_gram91_run64 : Option (Grid 12) := box27919_8_gram91_run64Rows.map Grid.ofRows
private theorem box27919_8_gram91_run64_eq : (box27919_8_gram91_run32.bind (run row27919Orientation.signs 3 0x95a2a592a542)) = box27919_8_gram91_run64 := by decide +kernel

private theorem box27919_8_gram91_run : box27919_8_gram90_left.bind (run row27919Orientation.signs 67 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a1949873617390739753965365b26352b152915261528132b2815271405153219670947021306320b17592838273917381739073605276427032b78154714371827152714271327150717031) = box27919_8_gram91_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a1949873617390739753965365b26352b152915261528132b2815271405153219670947021306320b17592838273917381739073605276427032b78154714371827152714271327150717031 box27919_8_gram91_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a19498736173907397539653 box27919_8_gram91_run32_eq (box27919_8_gram91_run64_eq))

def box27919_8_gram91 : Tree 12 := .close 67 0x95a2a592a5429532a2915271a2b692b6ba86a194a57492838273a543a842a7429132a291b28184714271425186219470213096203210a8b992b6a1949873617390739753965365b26352b152915261528132b2815271405153219670947021306320b17592838273917381739073605276427032b78154714371827152714271327150717031
private theorem box27919_8_gram91_checked : box27919_8_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram91_run (by decide +kernel)

private def box27919_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram90_right.bind (run row27919Orientation.signs 32 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9b175b152b781b2819670b175b152b781b2817621b1756173b7816320b78560849073975394538571847153414031817380736152764254714371527142717031))).map Grid.toRows)
private def box27919_8_gram92_run0 : Option (Grid 12) := box27919_8_gram92_run0Rows.map Grid.ofRows
private theorem box27919_8_gram92_run0_eq : (box27919_8_gram90_right.bind (run row27919Orientation.signs 32 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9b175b152b781b2819670b175b152b781b2817621b1756173b7816320b78560849073975394538571847153414031817380736152764254714371527142717031)) = box27919_8_gram92_run0 := by decide +kernel

private def box27919_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram92_run0.bind (run row27919Orientation.signs 32 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9))).map Grid.toRows)
private def box27919_8_gram92_run32 : Option (Grid 12) := box27919_8_gram92_run32Rows.map Grid.ofRows
private theorem box27919_8_gram92_run32_eq : (box27919_8_gram92_run0.bind (run row27919Orientation.signs 32 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9)) = box27919_8_gram92_run32 := by decide +kernel

private def box27919_8_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram92_run32.bind (run row27919Orientation.signs 5 0x618460846173632064a9))).map Grid.toRows)
private def box27919_8_gram92_run64 : Option (Grid 12) := box27919_8_gram92_run64Rows.map Grid.ofRows
private theorem box27919_8_gram92_run64_eq : (box27919_8_gram92_run32.bind (run row27919Orientation.signs 5 0x618460846173632064a9)) = box27919_8_gram92_run64 := by decide +kernel

private theorem box27919_8_gram92_run : box27919_8_gram90_right.bind (run row27919Orientation.signs 69 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9b175b152b781b2819670b175b152b781b2817621b1756173b7816320b78560849073975394538571847153414031817380736152764254714371527142717031) = box27919_8_gram92_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9b175b152b781b2819670b175b152b781b2817621b1756173b7816320b78560849073975394538571847153414031817380736152764254714371527142717031 box27919_8_gram92_run0_eq (run_from_eq row27919Orientation.signs 32 5 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9 box27919_8_gram92_run32_eq (box27919_8_gram92_run64_eq))

private def box27919_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram92_run64 0 0 3 7 (85784143489685) false).map Grid.toRows)
private def box27919_8_gram92_left : Option (Grid 12) := box27919_8_gram92_leftRows.map Grid.ofRows
private theorem box27919_8_gram92_left_eq : splitChild? row27919Orientation.signs box27919_8_gram92_run64 0 0 3 7 (85784143489685) false = box27919_8_gram92_left := by decide +kernel

private def box27919_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram92_run64 0 0 3 7 (85784143489685) true).map Grid.toRows)
private def box27919_8_gram92_right : Option (Grid 12) := box27919_8_gram92_rightRows.map Grid.ofRows
private theorem box27919_8_gram92_right_eq : splitChild? row27919Orientation.signs box27919_8_gram92_run64 0 0 3 7 (85784143489685) true = box27919_8_gram92_right := by decide +kernel

private def box27919_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram92_left.bind (run row27919Orientation.signs 4 0x21b6618286216180))).map Grid.toRows)
private def box27919_8_gram93_run0 : Option (Grid 12) := box27919_8_gram93_run0Rows.map Grid.ofRows
private theorem box27919_8_gram93_run0_eq : (box27919_8_gram92_left.bind (run row27919Orientation.signs 4 0x21b6618286216180)) = box27919_8_gram93_run0 := by decide +kernel

private theorem box27919_8_gram93_run : box27919_8_gram92_left.bind (run row27919Orientation.signs 4 0x21b6618286216180) = box27919_8_gram93_run0 :=
  box27919_8_gram93_run0_eq

def box27919_8_gram93 : Tree 12 := .close 4 0x21b6618286216180
private theorem box27919_8_gram93_checked : box27919_8_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram92_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram93_run (by decide +kernel)

private def box27919_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram92_right.bind (run row27919Orientation.signs 4 0x21b6618286216180))).map Grid.toRows)
private def box27919_8_gram94_run0 : Option (Grid 12) := box27919_8_gram94_run0Rows.map Grid.ofRows
private theorem box27919_8_gram94_run0_eq : (box27919_8_gram92_right.bind (run row27919Orientation.signs 4 0x21b6618286216180)) = box27919_8_gram94_run0 := by decide +kernel

private theorem box27919_8_gram94_run : box27919_8_gram92_right.bind (run row27919Orientation.signs 4 0x21b6618286216180) = box27919_8_gram94_run0 :=
  box27919_8_gram94_run0_eq

def box27919_8_gram94 : Tree 12 := .close 4 0x21b6618286216180
private theorem box27919_8_gram94_checked : box27919_8_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram94_run (by decide +kernel)

def box27919_8_gram92 : Tree 12 := .split 69 0x618460846173632064a96084962064a992b66084962064a992b66084b281962064a992b6b1756084b781b281962064a992b6b175b152b781b281962092b6b1756084b152b781b28164a9b175b152b781b2819670b175b152b781b2817621b1756173b7816320b78560849073975394538571847153414031817380736152764254714371527142717031 3 7 (85784143489685) box27919_8_gram93 box27919_8_gram94
private theorem box27919_8_gram92_checked : box27919_8_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram92_run box27919_8_gram92_left_eq box27919_8_gram92_right_eq box27919_8_gram93_checked box27919_8_gram94_checked

def box27919_8_gram90 : Tree 12 := .split 22 0x9283827350734251532121303210213032102130321021303210978340319870213080739753437132717031 1 7 (-97339254233611) box27919_8_gram91 box27919_8_gram92
private theorem box27919_8_gram90_checked : box27919_8_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram90_run box27919_8_gram90_left_eq box27919_8_gram90_right_eq box27919_8_gram91_checked box27919_8_gram92_checked

def box27919_8_gram86 : Tree 12 := .split 1 0x5471 3 7 (80006588117722) box27919_8_gram87 box27919_8_gram90
private theorem box27919_8_gram86_checked : box27919_8_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram86_run box27919_8_gram86_left_eq box27919_8_gram86_right_eq box27919_8_gram87_checked box27919_8_gram90_checked

def box27919_8_gram80 : Tree 12 := .split 3 0x852143509783 1 7 (-103116809605574) box27919_8_gram81 box27919_8_gram86
private theorem box27919_8_gram80_checked : box27919_8_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram80_run box27919_8_gram80_left_eq box27919_8_gram80_right_eq box27919_8_gram81_checked box27919_8_gram86_checked

private def box27919_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram79_right.bind (run row27919Orientation.signs 32 0x6084807370637653645365826082437263528532803240818471547143715271427142518621732153212130632061203210827361526052813271328032703250325271732121303210827321733271))).map Grid.toRows)
private def box27919_8_gram95_run0 : Option (Grid 12) := box27919_8_gram95_run0Rows.map Grid.ofRows
private theorem box27919_8_gram95_run0_eq : (box27919_8_gram79_right.bind (run row27919Orientation.signs 32 0x6084807370637653645365826082437263528532803240818471547143715271427142518621732153212130632061203210827361526052813271328032703250325271732121303210827321733271)) = box27919_8_gram95_run0 := by decide +kernel

private def box27919_8_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram95_run0.bind (run row27919Orientation.signs 8 0x60848073706376536453658260824372))).map Grid.toRows)
private def box27919_8_gram95_run32 : Option (Grid 12) := box27919_8_gram95_run32Rows.map Grid.ofRows
private theorem box27919_8_gram95_run32_eq : (box27919_8_gram95_run0.bind (run row27919Orientation.signs 8 0x60848073706376536453658260824372)) = box27919_8_gram95_run32 := by decide +kernel

private theorem box27919_8_gram95_run : box27919_8_gram79_right.bind (run row27919Orientation.signs 40 0x6084807370637653645365826082437263528532803240818471547143715271427142518621732153212130632061203210827361526052813271328032703250325271732121303210827321733271) = box27919_8_gram95_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x6084807370637653645365826082437263528532803240818471547143715271427142518621732153212130632061203210827361526052813271328032703250325271732121303210827321733271 box27919_8_gram95_run0_eq (box27919_8_gram95_run32_eq)

def box27919_8_gram95 : Tree 12 := .close 40 0x6084807370637653645365826082437263528532803240818471547143715271427142518621732153212130632061203210827361526052813271328032703250325271732121303210827321733271
private theorem box27919_8_gram95_checked : box27919_8_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram95_run (by decide +kernel)

def box27919_8_gram79 : Tree 12 := .split 11 0x50213210975321303210213032102130547182713271 3 7 (91561698861648) box27919_8_gram80 box27919_8_gram95
theorem box27919_8_gram79_checked : box27919_8_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram79_run box27919_8_gram79_left_eq box27919_8_gram79_right_eq box27919_8_gram80_checked box27919_8_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
