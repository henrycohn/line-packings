module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

/-! # Gram checks for row 27768 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram56_right.bind (run row27768Orientation.signs 8 0x73a2a321764252a1a271a25152103210))).map Grid.toRows)
private def box27768_11_gram72_run0 : Option (Grid 12) := box27768_11_gram72_run0Rows.map Grid.ofRows
private theorem box27768_11_gram72_run0_eq : (box27768_11_gram56_right.bind (run row27768Orientation.signs 8 0x73a2a321764252a1a271a25152103210)) = box27768_11_gram72_run0 := by decide +kernel

private theorem box27768_11_gram72_run : box27768_11_gram56_right.bind (run row27768Orientation.signs 8 0x73a2a321764252a1a271a25152103210) = box27768_11_gram72_run0 :=
  box27768_11_gram72_run0_eq

private def box27768_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram72_run0 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box27768_11_gram72_left : Option (Grid 12) := box27768_11_gram72_leftRows.map Grid.ofRows
private theorem box27768_11_gram72_left_eq : splitChild? row27768Orientation.signs box27768_11_gram72_run0 0 0 0 5 (141247229609602) false = box27768_11_gram72_left := by decide +kernel

private def box27768_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram72_run0 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box27768_11_gram72_right : Option (Grid 12) := box27768_11_gram72_rightRows.map Grid.ofRows
private theorem box27768_11_gram72_right_eq : splitChild? row27768Orientation.signs box27768_11_gram72_run0 0 0 0 5 (141247229609602) true = box27768_11_gram72_right := by decide +kernel

private def box27768_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram72_left.bind (run row27768Orientation.signs 7 0x905395406320a054905340515310))).map Grid.toRows)
private def box27768_11_gram73_run0 : Option (Grid 12) := box27768_11_gram73_run0Rows.map Grid.ofRows
private theorem box27768_11_gram73_run0_eq : (box27768_11_gram72_left.bind (run row27768Orientation.signs 7 0x905395406320a054905340515310)) = box27768_11_gram73_run0 := by decide +kernel

private theorem box27768_11_gram73_run : box27768_11_gram72_left.bind (run row27768Orientation.signs 7 0x905395406320a054905340515310) = box27768_11_gram73_run0 :=
  box27768_11_gram73_run0_eq

private def box27768_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram73_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27768_11_gram73_left : Option (Grid 12) := box27768_11_gram73_leftRows.map Grid.ofRows
private theorem box27768_11_gram73_left_eq : splitChild? row27768Orientation.signs box27768_11_gram73_run0 0 0 1 2 (73850986329107) false = box27768_11_gram73_left := by decide +kernel

private def box27768_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram73_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27768_11_gram73_right : Option (Grid 12) := box27768_11_gram73_rightRows.map Grid.ofRows
private theorem box27768_11_gram73_right_eq : splitChild? row27768Orientation.signs box27768_11_gram73_run0 0 0 1 2 (73850986329107) true = box27768_11_gram73_right := by decide +kernel

private def box27768_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram73_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a27173213210))).map Grid.toRows)
private def box27768_11_gram74_run0 : Option (Grid 12) := box27768_11_gram74_run0Rows.map Grid.ofRows
private theorem box27768_11_gram74_run0_eq : (box27768_11_gram73_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a27173213210)) = box27768_11_gram74_run0 := by decide +kernel

private theorem box27768_11_gram74_run : box27768_11_gram73_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a27173213210) = box27768_11_gram74_run0 :=
  box27768_11_gram74_run0_eq

private def box27768_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram74_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27768_11_gram74_left : Option (Grid 12) := box27768_11_gram74_leftRows.map Grid.ofRows
private theorem box27768_11_gram74_left_eq : splitChild? row27768Orientation.signs box27768_11_gram74_run0 0 0 0 5 (130084915540918) false = box27768_11_gram74_left := by decide +kernel

private def box27768_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram74_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27768_11_gram74_right : Option (Grid 12) := box27768_11_gram74_rightRows.map Grid.ofRows
private theorem box27768_11_gram74_right_eq : splitChild? row27768Orientation.signs box27768_11_gram74_run0 0 0 0 5 (130084915540918) true = box27768_11_gram74_right := by decide +kernel

private def box27768_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram74_left.bind (run row27768Orientation.signs 10 0x9253435091509540b26490534251405153105210))).map Grid.toRows)
private def box27768_11_gram75_run0 : Option (Grid 12) := box27768_11_gram75_run0Rows.map Grid.ofRows
private theorem box27768_11_gram75_run0_eq : (box27768_11_gram74_left.bind (run row27768Orientation.signs 10 0x9253435091509540b26490534251405153105210)) = box27768_11_gram75_run0 := by decide +kernel

private theorem box27768_11_gram75_run : box27768_11_gram74_left.bind (run row27768Orientation.signs 10 0x9253435091509540b26490534251405153105210) = box27768_11_gram75_run0 :=
  box27768_11_gram75_run0_eq

private def box27768_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram75_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27768_11_gram75_left : Option (Grid 12) := box27768_11_gram75_leftRows.map Grid.ofRows
private theorem box27768_11_gram75_left_eq : splitChild? row27768Orientation.signs box27768_11_gram75_run0 0 0 1 2 (65791817008439) false = box27768_11_gram75_left := by decide +kernel

private def box27768_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram75_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27768_11_gram75_right : Option (Grid 12) := box27768_11_gram75_rightRows.map Grid.ofRows
private theorem box27768_11_gram75_right_eq : splitChild? row27768Orientation.signs box27768_11_gram75_run0 0 0 1 2 (65791817008439) true = box27768_11_gram75_right := by decide +kernel

private def box27768_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram75_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983282a18671a27176219650964071546152605275329231732152103210))).map Grid.toRows)
private def box27768_11_gram76_run0 : Option (Grid 12) := box27768_11_gram76_run0Rows.map Grid.ofRows
private theorem box27768_11_gram76_run0_eq : (box27768_11_gram75_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983282a18671a27176219650964071546152605275329231732152103210)) = box27768_11_gram76_run0 := by decide +kernel

private theorem box27768_11_gram76_run : box27768_11_gram75_left.bind (run row27768Orientation.signs 18 0x86b996b898b6983282a18671a27176219650964071546152605275329231732152103210) = box27768_11_gram76_run0 :=
  box27768_11_gram76_run0_eq

def box27768_11_gram76 : Tree 12 := .close 18 0x86b996b898b6983282a18671a27176219650964071546152605275329231732152103210
private theorem box27768_11_gram76_checked : box27768_11_gram76.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram76_run (by decide +kernel)

private def box27768_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram75_right.bind (run row27768Orientation.signs 32 0x862186b996b898b682b6b2968273b243b342983287a182a18671a27176217321b490965096407154b0839253b492b062615260527532425192317321802152103210))).map Grid.toRows)
private def box27768_11_gram77_run0 : Option (Grid 12) := box27768_11_gram77_run0Rows.map Grid.ofRows
private theorem box27768_11_gram77_run0_eq : (box27768_11_gram75_right.bind (run row27768Orientation.signs 32 0x862186b996b898b682b6b2968273b243b342983287a182a18671a27176217321b490965096407154b0839253b492b062615260527532425192317321802152103210)) = box27768_11_gram77_run0 := by decide +kernel

private def box27768_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram77_run0.bind (run row27768Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27768_11_gram77_run32 : Option (Grid 12) := box27768_11_gram77_run32Rows.map Grid.ofRows
private theorem box27768_11_gram77_run32_eq : (box27768_11_gram77_run0.bind (run row27768Orientation.signs 1 0x8621)) = box27768_11_gram77_run32 := by decide +kernel

private theorem box27768_11_gram77_run : box27768_11_gram75_right.bind (run row27768Orientation.signs 33 0x862186b996b898b682b6b2968273b243b342983287a182a18671a27176217321b490965096407154b0839253b492b062615260527532425192317321802152103210) = box27768_11_gram77_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x862186b996b898b682b6b2968273b243b342983287a182a18671a27176217321b490965096407154b0839253b492b062615260527532425192317321802152103210 box27768_11_gram77_run0_eq (box27768_11_gram77_run32_eq)

def box27768_11_gram77 : Tree 12 := .close 33 0x862186b996b898b682b6b2968273b243b342983287a182a18671a27176217321b490965096407154b0839253b492b062615260527532425192317321802152103210
private theorem box27768_11_gram77_checked : box27768_11_gram77.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram77_run (by decide +kernel)

def box27768_11_gram75 : Tree 12 := .split 10 0x9253435091509540b26490534251405153105210 1 2 (65791817008439) box27768_11_gram76 box27768_11_gram77
private theorem box27768_11_gram75_checked : box27768_11_gram75.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram75_run box27768_11_gram75_left_eq box27768_11_gram75_right_eq box27768_11_gram76_checked box27768_11_gram77_checked

private def box27768_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram74_right.bind (run row27768Orientation.signs 32 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832923196509640954086b998b6a09591549053a952983292319650964095409154905386717621602191509540a475a95390536152605275324051954053105210))).map Grid.toRows)
private def box27768_11_gram78_run0 : Option (Grid 12) := box27768_11_gram78_run0Rows.map Grid.ofRows
private theorem box27768_11_gram78_run0_eq : (box27768_11_gram74_right.bind (run row27768Orientation.signs 32 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832923196509640954086b998b6a09591549053a952983292319650964095409154905386717621602191509540a475a95390536152605275324051954053105210)) = box27768_11_gram78_run0 := by decide +kernel

private def box27768_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram78_run0.bind (run row27768Orientation.signs 32 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832))).map Grid.toRows)
private def box27768_11_gram78_run32 : Option (Grid 12) := box27768_11_gram78_run32Rows.map Grid.ofRows
private theorem box27768_11_gram78_run32_eq : (box27768_11_gram78_run0.bind (run row27768Orientation.signs 32 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832)) = box27768_11_gram78_run32 := by decide +kernel

private def box27768_11_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram78_run32.bind (run row27768Orientation.signs 27 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a980))).map Grid.toRows)
private def box27768_11_gram78_run64 : Option (Grid 12) := box27768_11_gram78_run64Rows.map Grid.ofRows
private theorem box27768_11_gram78_run64_eq : (box27768_11_gram78_run32.bind (run row27768Orientation.signs 27 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a980)) = box27768_11_gram78_run64 := by decide +kernel

private theorem box27768_11_gram78_run : box27768_11_gram74_right.bind (run row27768Orientation.signs 91 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832923196509640954086b998b6a09591549053a952983292319650964095409154905386717621602191509540a475a95390536152605275324051954053105210) = box27768_11_gram78_run64 :=
  run_from_eq row27768Orientation.signs 32 59 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832923196509640954086b998b6a09591549053a952983292319650964095409154905386717621602191509540a475a95390536152605275324051954053105210 box27768_11_gram78_run0_eq (run_from_eq row27768Orientation.signs 32 27 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832 box27768_11_gram78_run32_eq (box27768_11_gram78_run64_eq))

def box27768_11_gram78 : Tree 12 := .close 91 0x826186b996b8618798b698a585938193a983a38287a182a18261862186b996b898b682b6b29698a5b26485938193867142314390a98086b998b698a5a095a95480a3859381938093a98096509640954086b998b6a09580a3809392539053a98096509640954086b998b6a09580a380939053a9529832923196509640954086b998b6a09591549053a952983292319650964095409154905386717621602191509540a475a95390536152605275324051954053105210
private theorem box27768_11_gram78_checked : box27768_11_gram78.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram78_run (by decide +kernel)

def box27768_11_gram74 : Tree 12 := .split 11 0x87a1872182a182a080a3a321a021a032a27173213210 0 5 (130084915540918) box27768_11_gram75 box27768_11_gram78
private theorem box27768_11_gram74_checked : box27768_11_gram74.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram74_run box27768_11_gram74_left_eq box27768_11_gram74_right_eq box27768_11_gram75_checked box27768_11_gram78_checked

private def box27768_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram73_right.bind (run row27768Orientation.signs 16 0x87a182717321a974715475a1a47571547532a03252a1a2518231732152103210))).map Grid.toRows)
private def box27768_11_gram79_run0 : Option (Grid 12) := box27768_11_gram79_run0Rows.map Grid.ofRows
private theorem box27768_11_gram79_run0_eq : (box27768_11_gram73_right.bind (run row27768Orientation.signs 16 0x87a182717321a974715475a1a47571547532a03252a1a2518231732152103210)) = box27768_11_gram79_run0 := by decide +kernel

private theorem box27768_11_gram79_run : box27768_11_gram73_right.bind (run row27768Orientation.signs 16 0x87a182717321a974715475a1a47571547532a03252a1a2518231732152103210) = box27768_11_gram79_run0 :=
  box27768_11_gram79_run0_eq

private def box27768_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram79_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27768_11_gram79_left : Option (Grid 12) := box27768_11_gram79_leftRows.map Grid.ofRows
private theorem box27768_11_gram79_left_eq : splitChild? row27768Orientation.signs box27768_11_gram79_run0 0 0 0 5 (130084915540918) false = box27768_11_gram79_left := by decide +kernel

private def box27768_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram79_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27768_11_gram79_right : Option (Grid 12) := box27768_11_gram79_rightRows.map Grid.ofRows
private theorem box27768_11_gram79_right_eq : splitChild? row27768Orientation.signs box27768_11_gram79_run0 0 0 0 5 (130084915540918) true = box27768_11_gram79_right := by decide +kernel

private def box27768_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram79_left.bind (run row27768Orientation.signs 18 0x9650964095407154905375a1602191509540715490536152605275324051954053105210))).map Grid.toRows)
private def box27768_11_gram80_run0 : Option (Grid 12) := box27768_11_gram80_run0Rows.map Grid.ofRows
private theorem box27768_11_gram80_run0_eq : (box27768_11_gram79_left.bind (run row27768Orientation.signs 18 0x9650964095407154905375a1602191509540715490536152605275324051954053105210)) = box27768_11_gram80_run0 := by decide +kernel

private theorem box27768_11_gram80_run : box27768_11_gram79_left.bind (run row27768Orientation.signs 18 0x9650964095407154905375a1602191509540715490536152605275324051954053105210) = box27768_11_gram80_run0 :=
  box27768_11_gram80_run0_eq

private def box27768_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram80_run0 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27768_11_gram80_left : Option (Grid 12) := box27768_11_gram80_leftRows.map Grid.ofRows
private theorem box27768_11_gram80_left_eq : splitChild? row27768Orientation.signs box27768_11_gram80_run0 0 0 1 2 (81910155649775) false = box27768_11_gram80_left := by decide +kernel

private def box27768_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram80_run0 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27768_11_gram80_right : Option (Grid 12) := box27768_11_gram80_rightRows.map Grid.ofRows
private theorem box27768_11_gram80_right_eq : splitChild? row27768Orientation.signs box27768_11_gram80_run0 0 0 1 2 (81910155649775) true = box27768_11_gram80_right := by decide +kernel

private def box27768_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram80_left.bind (run row27768Orientation.signs 28 0xa6838673a653a382738287a182617621a3217321632186b996b863a898b6715461529832753282a18671a2519231a6217621a32152103210))).map Grid.toRows)
private def box27768_11_gram81_run0 : Option (Grid 12) := box27768_11_gram81_run0Rows.map Grid.ofRows
private theorem box27768_11_gram81_run0_eq : (box27768_11_gram80_left.bind (run row27768Orientation.signs 28 0xa6838673a653a382738287a182617621a3217321632186b996b863a898b6715461529832753282a18671a2519231a6217621a32152103210)) = box27768_11_gram81_run0 := by decide +kernel

private theorem box27768_11_gram81_run : box27768_11_gram80_left.bind (run row27768Orientation.signs 28 0xa6838673a653a382738287a182617621a3217321632186b996b863a898b6715461529832753282a18671a2519231a6217621a32152103210) = box27768_11_gram81_run0 :=
  box27768_11_gram81_run0_eq

def box27768_11_gram81 : Tree 12 := .close 28 0xa6838673a653a382738287a182617621a3217321632186b996b863a898b6715461529832753282a18671a2519231a6217621a32152103210
private theorem box27768_11_gram81_checked : box27768_11_gram81.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram81_run (by decide +kernel)

private def box27768_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram80_right.bind (run row27768Orientation.signs 25 0x8162813282a18261a25186b996b898b686a5a17585938573a653635261529832753287a182a1a2519231a321732152103210))).map Grid.toRows)
private def box27768_11_gram82_run0 : Option (Grid 12) := box27768_11_gram82_run0Rows.map Grid.ofRows
private theorem box27768_11_gram82_run0_eq : (box27768_11_gram80_right.bind (run row27768Orientation.signs 25 0x8162813282a18261a25186b996b898b686a5a17585938573a653635261529832753287a182a1a2519231a321732152103210)) = box27768_11_gram82_run0 := by decide +kernel

private theorem box27768_11_gram82_run : box27768_11_gram80_right.bind (run row27768Orientation.signs 25 0x8162813282a18261a25186b996b898b686a5a17585938573a653635261529832753287a182a1a2519231a321732152103210) = box27768_11_gram82_run0 :=
  box27768_11_gram82_run0_eq

def box27768_11_gram82 : Tree 12 := .close 25 0x8162813282a18261a25186b996b898b686a5a17585938573a653635261529832753287a182a1a2519231a321732152103210
private theorem box27768_11_gram82_checked : box27768_11_gram82.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram82_run (by decide +kernel)

def box27768_11_gram80 : Tree 12 := .split 18 0x9650964095407154905375a1602191509540715490536152605275324051954053105210 1 2 (81910155649775) box27768_11_gram81 box27768_11_gram82
private theorem box27768_11_gram80_checked : box27768_11_gram80.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram80_run box27768_11_gram80_left_eq box27768_11_gram80_right_eq box27768_11_gram81_checked box27768_11_gram82_checked

private def box27768_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram79_right.bind (run row27768Orientation.signs 32 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210))).map Grid.toRows)
private def box27768_11_gram83_run0 : Option (Grid 12) := box27768_11_gram83_run0Rows.map Grid.ofRows
private theorem box27768_11_gram83_run0_eq : (box27768_11_gram79_right.bind (run row27768Orientation.signs 32 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210)) = box27768_11_gram83_run0 := by decide +kernel

private def box27768_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram83_run0.bind (run row27768Orientation.signs 17 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a1))).map Grid.toRows)
private def box27768_11_gram83_run32 : Option (Grid 12) := box27768_11_gram83_run32Rows.map Grid.ofRows
private theorem box27768_11_gram83_run32_eq : (box27768_11_gram83_run0.bind (run row27768Orientation.signs 17 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a1)) = box27768_11_gram83_run32 := by decide +kernel

private theorem box27768_11_gram83_run : box27768_11_gram79_right.bind (run row27768Orientation.signs 49 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210) = box27768_11_gram83_run32 :=
  run_from_eq row27768Orientation.signs 32 17 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210 box27768_11_gram83_run0_eq (box27768_11_gram83_run32_eq)

def box27768_11_gram83 : Tree 12 := .close 49 0x846086b996b898b698a596a564a5a9748064a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210
private theorem box27768_11_gram83_checked : box27768_11_gram83.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram83_run (by decide +kernel)

def box27768_11_gram79 : Tree 12 := .split 16 0x87a182717321a974715475a1a47571547532a03252a1a2518231732152103210 0 5 (130084915540918) box27768_11_gram80 box27768_11_gram83
private theorem box27768_11_gram79_checked : box27768_11_gram79.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram79_run box27768_11_gram79_left_eq box27768_11_gram79_right_eq box27768_11_gram80_checked box27768_11_gram83_checked

def box27768_11_gram73 : Tree 12 := .split 7 0x905395406320a054905340515310 1 2 (73850986329107) box27768_11_gram74 box27768_11_gram79
private theorem box27768_11_gram73_checked : box27768_11_gram73.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram73_run box27768_11_gram73_left_eq box27768_11_gram73_right_eq box27768_11_gram74_checked box27768_11_gram79_checked

private def box27768_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram72_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310a095a354735480a34031a0214390a9409540a095a975a4759754a3549043a0427532a0325341732143904310905373a2a452a251425140514350954053105210))).map Grid.toRows)
private def box27768_11_gram84_run0 : Option (Grid 12) := box27768_11_gram84_run0Rows.map Grid.ofRows
private theorem box27768_11_gram84_run0_eq : (box27768_11_gram72_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310a095a354735480a34031a0214390a9409540a095a975a4759754a3549043a0427532a0325341732143904310905373a2a452a251425140514350954053105210)) = box27768_11_gram84_run0 := by decide +kernel

private def box27768_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram84_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310))).map Grid.toRows)
private def box27768_11_gram84_run32 : Option (Grid 12) := box27768_11_gram84_run32Rows.map Grid.ofRows
private theorem box27768_11_gram84_run32_eq : (box27768_11_gram84_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310)) = box27768_11_gram84_run32 := by decide +kernel

private def box27768_11_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram84_run32.bind (run row27768Orientation.signs 16 0x86b996b898b698a0965096408640a09550946084a95490538043a95260525341))).map Grid.toRows)
private def box27768_11_gram84_run64 : Option (Grid 12) := box27768_11_gram84_run64Rows.map Grid.ofRows
private theorem box27768_11_gram84_run64_eq : (box27768_11_gram84_run32.bind (run row27768Orientation.signs 16 0x86b996b898b698a0965096408640a09550946084a95490538043a95260525341)) = box27768_11_gram84_run64 := by decide +kernel

private theorem box27768_11_gram84_run : box27768_11_gram72_right.bind (run row27768Orientation.signs 80 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310a095a354735480a34031a0214390a9409540a095a975a4759754a3549043a0427532a0325341732143904310905373a2a452a251425140514350954053105210) = box27768_11_gram84_run64 :=
  run_from_eq row27768Orientation.signs 32 48 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310a095a354735480a34031a0214390a9409540a095a975a4759754a3549043a0427532a0325341732143904310905373a2a452a251425140514350954053105210 box27768_11_gram84_run0_eq (run_from_eq row27768Orientation.signs 32 16 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310 box27768_11_gram84_run32_eq (box27768_11_gram84_run64_eq))

def box27768_11_gram84 : Tree 12 := .close 80 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095404310a0955094a954905380435341403184a0439095404310a095a4755094a97480a390437532843282a1403182a0439095404310a095a354735480a34031a0214390a9409540a095a975a4759754a3549043a0427532a0325341732143904310905373a2a452a251425140514350954053105210
private theorem box27768_11_gram84_checked : box27768_11_gram84.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram84_run (by decide +kernel)

def box27768_11_gram72 : Tree 12 := .split 8 0x73a2a321764252a1a271a25152103210 0 5 (141247229609602) box27768_11_gram73 box27768_11_gram84
theorem box27768_11_gram72_checked : box27768_11_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram72_run box27768_11_gram72_left_eq box27768_11_gram72_right_eq box27768_11_gram73_checked box27768_11_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
