module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1054_right.bind (run row17503Orientation.signs 8 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371a94191a891a4718387a184a1a981a031))).map Grid.toRows)
private def box17503_11_gram1092_run0 : Option (Grid 11) := box17503_11_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1092_run0_eq : (box17503_11_gram1054_right.bind (run row17503Orientation.signs 8 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371a94191a891a4718387a184a1a981a031)) = box17503_11_gram1092_run0 := by decide +kernel

private def box17503_11_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1092_run0.bind (run row17503Orientation.signs 8 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371))).map Grid.toRows)
private def box17503_11_gram1092_run8 : Option (Grid 11) := box17503_11_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1092_run8_eq : (box17503_11_gram1092_run0.bind (run row17503Orientation.signs 8 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371)) = box17503_11_gram1092_run8 := by decide +kernel

private def box17503_11_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1092_run8.bind (run row17503Orientation.signs 6 0x51a49031519891a495a354a1))).map Grid.toRows)
private def box17503_11_gram1092_run16 : Option (Grid 11) := box17503_11_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1092_run16_eq : (box17503_11_gram1092_run8.bind (run row17503Orientation.signs 6 0x51a49031519891a495a354a1)) = box17503_11_gram1092_run16 := by decide +kernel

private theorem box17503_11_gram1092_run : box17503_11_gram1054_right.bind (run row17503Orientation.signs 22 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371a94191a891a4718387a184a1a981a031) = box17503_11_gram1092_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371a94191a891a4718387a184a1a981a031 box17503_11_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371 box17503_11_gram1092_run8_eq (box17503_11_gram1092_run16_eq))

private def box17503_11_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1092_run16 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram1092_left : Option (Grid 11) := box17503_11_gram1092_leftRows.map Grid.ofRows
private theorem box17503_11_gram1092_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1092_run16 0 0 8 10 (-124518222493662) false = box17503_11_gram1092_left := by decide +kernel

private def box17503_11_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1092_run16 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram1092_right : Option (Grid 11) := box17503_11_gram1092_rightRows.map Grid.ofRows
private theorem box17503_11_gram1092_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1092_run16 0 0 8 10 (-124518222493662) true = box17503_11_gram1092_right := by decide +kernel

private def box17503_11_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1092_left.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7a28591a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_11_gram1093_run0 : Option (Grid 11) := box17503_11_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1093_run0_eq : (box17503_11_gram1092_left.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7a28591a4718387a184a140a1a981a081)) = box17503_11_gram1093_run0 := by decide +kernel

private def box17503_11_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1093_run0.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7))).map Grid.toRows)
private def box17503_11_gram1093_run8 : Option (Grid 11) := box17503_11_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1093_run8_eq : (box17503_11_gram1093_run0.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7)) = box17503_11_gram1093_run8 := by decide +kernel

private def box17503_11_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1093_run8.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a9418031))).map Grid.toRows)
private def box17503_11_gram1093_run16 : Option (Grid 11) := box17503_11_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1093_run16_eq : (box17503_11_gram1093_run8.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a9418031)) = box17503_11_gram1093_run16 := by decide +kernel

private def box17503_11_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1093_run16.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a3))).map Grid.toRows)
private def box17503_11_gram1093_run24 : Option (Grid 11) := box17503_11_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1093_run24_eq : (box17503_11_gram1093_run16.bind (run row17503Orientation.signs 8 0x6052504240a1608186716571519861874296a1946194508495a3)) = box17503_11_gram1093_run24 := by decide +kernel

private def box17503_11_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1093_run24.bind (run row17503Orientation.signs 5 0x6052504240a160818671))).map Grid.toRows)
private def box17503_11_gram1093_run32 : Option (Grid 11) := box17503_11_gram1093_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1093_run32_eq : (box17503_11_gram1093_run24.bind (run row17503Orientation.signs 5 0x6052504240a160818671)) = box17503_11_gram1093_run32 := by decide +kernel

private theorem box17503_11_gram1093_run : box17503_11_gram1092_left.bind (run row17503Orientation.signs 37 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7a28591a4718387a184a140a1a981a081) = box17503_11_gram1093_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7a28591a4718387a184a140a1a981a081 box17503_11_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7 box17503_11_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a9418031 box17503_11_gram1093_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x6052504240a1608186716571519861874296a1946194508495a3 box17503_11_gram1093_run24_eq (box17503_11_gram1093_run32_eq))))

def box17503_11_gram1093 : Tree 11 := .close 37 0x6052504240a1608186716571519861874296a1946194508495a354a38491a391439193819271a941803142a0648081a997a875a853a891a886a7a28591a4718387a184a140a1a981a081
private theorem box17503_11_gram1093_checked : box17503_11_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1092_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1093_run (by decide +kernel)

private def box17503_11_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1092_right.bind (run row17503Orientation.signs 6 0x54a354a153a891a851a454a1))).map Grid.toRows)
private def box17503_11_gram1094_run0 : Option (Grid 11) := box17503_11_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1094_run0_eq : (box17503_11_gram1092_right.bind (run row17503Orientation.signs 6 0x54a354a153a891a851a454a1)) = box17503_11_gram1094_run0 := by decide +kernel

private theorem box17503_11_gram1094_run : box17503_11_gram1092_right.bind (run row17503Orientation.signs 6 0x54a354a153a891a851a454a1) = box17503_11_gram1094_run0 :=
  box17503_11_gram1094_run0_eq

private def box17503_11_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1094_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1094_left : Option (Grid 11) := box17503_11_gram1094_leftRows.map Grid.ofRows
private theorem box17503_11_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1094_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1094_left := by decide +kernel

private def box17503_11_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1094_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1094_right : Option (Grid 11) := box17503_11_gram1094_rightRows.map Grid.ofRows
private theorem box17503_11_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1094_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1094_right := by decide +kernel

private def box17503_11_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1094_left.bind (run row17503Orientation.signs 6 0x86a7504384a1a08140818031))).map Grid.toRows)
private def box17503_11_gram1095_run0 : Option (Grid 11) := box17503_11_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1095_run0_eq : (box17503_11_gram1094_left.bind (run row17503Orientation.signs 6 0x86a7504384a1a08140818031)) = box17503_11_gram1095_run0 := by decide +kernel

private theorem box17503_11_gram1095_run : box17503_11_gram1094_left.bind (run row17503Orientation.signs 6 0x86a7504384a1a08140818031) = box17503_11_gram1095_run0 :=
  box17503_11_gram1095_run0_eq

private def box17503_11_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1095_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1095_left : Option (Grid 11) := box17503_11_gram1095_leftRows.map Grid.ofRows
private theorem box17503_11_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1095_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1095_left := by decide +kernel

private def box17503_11_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1095_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1095_right : Option (Grid 11) := box17503_11_gram1095_rightRows.map Grid.ofRows
private theorem box17503_11_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1095_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1095_right := by decide +kernel

private def box17503_11_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1095_left.bind (run row17503Orientation.signs 8 0x849064805198608495a354a3978193814381908186716194a9416480605250a891a484a140a1a941a031))).map Grid.toRows)
private def box17503_11_gram1096_run0 : Option (Grid 11) := box17503_11_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1096_run0_eq : (box17503_11_gram1095_left.bind (run row17503Orientation.signs 8 0x849064805198608495a354a3978193814381908186716194a9416480605250a891a484a140a1a941a031)) = box17503_11_gram1096_run0 := by decide +kernel

private def box17503_11_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1096_run0.bind (run row17503Orientation.signs 8 0x849064805198608495a354a3978193814381908186716194a941))).map Grid.toRows)
private def box17503_11_gram1096_run8 : Option (Grid 11) := box17503_11_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1096_run8_eq : (box17503_11_gram1096_run0.bind (run row17503Orientation.signs 8 0x849064805198608495a354a3978193814381908186716194a941)) = box17503_11_gram1096_run8 := by decide +kernel

private def box17503_11_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1096_run8.bind (run row17503Orientation.signs 5 0x849064805198608495a3))).map Grid.toRows)
private def box17503_11_gram1096_run16 : Option (Grid 11) := box17503_11_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1096_run16_eq : (box17503_11_gram1096_run8.bind (run row17503Orientation.signs 5 0x849064805198608495a3)) = box17503_11_gram1096_run16 := by decide +kernel

private theorem box17503_11_gram1096_run : box17503_11_gram1095_left.bind (run row17503Orientation.signs 21 0x849064805198608495a354a3978193814381908186716194a9416480605250a891a484a140a1a941a031) = box17503_11_gram1096_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x849064805198608495a354a3978193814381908186716194a9416480605250a891a484a140a1a941a031 box17503_11_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x849064805198608495a354a3978193814381908186716194a941 box17503_11_gram1096_run8_eq (box17503_11_gram1096_run16_eq))

private def box17503_11_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1096_run16 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram1096_left : Option (Grid 11) := box17503_11_gram1096_leftRows.map Grid.ofRows
private theorem box17503_11_gram1096_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1096_run16 0 0 8 10 (-112041907122223) false = box17503_11_gram1096_left := by decide +kernel

private def box17503_11_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1096_run16 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram1096_right : Option (Grid 11) := box17503_11_gram1096_rightRows.map Grid.ofRows
private theorem box17503_11_gram1096_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1096_run16 0 0 8 10 (-112041907122223) true = box17503_11_gram1096_right := by decide +kernel

private def box17503_11_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1096_left.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_11_gram1097_run0 : Option (Grid 11) := box17503_11_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1097_run0_eq : (box17503_11_gram1096_left.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081)) = box17503_11_gram1097_run0 := by decide +kernel

private def box17503_11_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1097_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4))).map Grid.toRows)
private def box17503_11_gram1097_run8 : Option (Grid 11) := box17503_11_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1097_run8_eq : (box17503_11_gram1097_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4)) = box17503_11_gram1097_run8 := by decide +kernel

private def box17503_11_gram1097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1097_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a8))).map Grid.toRows)
private def box17503_11_gram1097_run16 : Option (Grid 11) := box17503_11_gram1097_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1097_run16_eq : (box17503_11_gram1097_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a8)) = box17503_11_gram1097_run16 := by decide +kernel

private def box17503_11_gram1097_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1097_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081))).map Grid.toRows)
private def box17503_11_gram1097_run24 : Option (Grid 11) := box17503_11_gram1097_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1097_run24_eq : (box17503_11_gram1097_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081)) = box17503_11_gram1097_run24 := by decide +kernel

private def box17503_11_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1097_run24.bind (run row17503Orientation.signs 4 0x5420509842964096))).map Grid.toRows)
private def box17503_11_gram1097_run32 : Option (Grid 11) := box17503_11_gram1097_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1097_run32_eq : (box17503_11_gram1097_run24.bind (run row17503Orientation.signs 4 0x5420509842964096)) = box17503_11_gram1097_run32 := by decide +kernel

private theorem box17503_11_gram1097_run : box17503_11_gram1096_left.bind (run row17503Orientation.signs 36 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081) = box17503_11_gram1097_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081 box17503_11_gram1097_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4 box17503_11_gram1097_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a8 box17503_11_gram1097_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5420509842964096609495a354a390626052938143819081 box17503_11_gram1097_run24_eq (box17503_11_gram1097_run32_eq))))

def box17503_11_gram1097 : Tree 11 := .close 36 0x5420509842964096609495a354a390626052938143819081a37192717251a94164802150652097a875a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081
private theorem box17503_11_gram1097_checked : box17503_11_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1096_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1097_run (by decide +kernel)

private def box17503_11_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1096_right.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342539381a94191803240429690626052438192714251215053a851a850a8))).map Grid.toRows)
private def box17503_11_gram1098_run0 : Option (Grid 11) := box17503_11_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1098_run0_eq : (box17503_11_gram1096_right.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342539381a94191803240429690626052438192714251215053a851a850a8)) = box17503_11_gram1098_run0 := by decide +kernel

private def box17503_11_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1098_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342539381a9419180324042969062))).map Grid.toRows)
private def box17503_11_gram1098_run8 : Option (Grid 11) := box17503_11_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1098_run8_eq : (box17503_11_gram1098_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342539381a9419180324042969062)) = box17503_11_gram1098_run8 := by decide +kernel

private def box17503_11_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1098_run8.bind (run row17503Orientation.signs 5 0x312032a9a28521a482a3))).map Grid.toRows)
private def box17503_11_gram1098_run16 : Option (Grid 11) := box17503_11_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1098_run16_eq : (box17503_11_gram1098_run8.bind (run row17503Orientation.signs 5 0x312032a9a28521a482a3)) = box17503_11_gram1098_run16 := by decide +kernel

private theorem box17503_11_gram1098_run : box17503_11_gram1096_right.bind (run row17503Orientation.signs 21 0x312032a9a28521a482a3a25342539381a94191803240429690626052438192714251215053a851a850a8) = box17503_11_gram1098_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a9a28521a482a3a25342539381a94191803240429690626052438192714251215053a851a850a8 box17503_11_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a9a28521a482a3a25342539381a9419180324042969062 box17503_11_gram1098_run8_eq (box17503_11_gram1098_run16_eq))

def box17503_11_gram1098 : Tree 11 := .close 21 0x312032a9a28521a482a3a25342539381a94191803240429690626052438192714251215053a851a850a8
private theorem box17503_11_gram1098_checked : box17503_11_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1096_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1098_run (by decide +kernel)

def box17503_11_gram1096 : Tree 11 := .split 21 0x849064805198608495a354a3978193814381908186716194a9416480605250a891a484a140a1a941a031 8 10 (-112041907122223) box17503_11_gram1097 box17503_11_gram1098
private theorem box17503_11_gram1096_checked : box17503_11_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1095_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1096_run box17503_11_gram1096_left_eq box17503_11_gram1096_right_eq box17503_11_gram1097_checked box17503_11_gram1098_checked

private def box17503_11_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1095_right.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183867387a140a1a981a081a371a0316480))).map Grid.toRows)
private def box17503_11_gram1099_run0 : Option (Grid 11) := box17503_11_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1099_run0_eq : (box17503_11_gram1095_right.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183867387a140a1a981a081a371a0316480)) = box17503_11_gram1099_run0 := by decide +kernel

private def box17503_11_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1099_run0.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183))).map Grid.toRows)
private def box17503_11_gram1099_run8 : Option (Grid 11) := box17503_11_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1099_run8_eq : (box17503_11_gram1099_run0.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183)) = box17503_11_gram1099_run8 := by decide +kernel

private def box17503_11_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1099_run8.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a85198))).map Grid.toRows)
private def box17503_11_gram1099_run16 : Option (Grid 11) := box17503_11_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1099_run16_eq : (box17503_11_gram1099_run8.bind (run row17503Orientation.signs 8 0x90626052908160819271976161802150652050a85198)) = box17503_11_gram1099_run16 := by decide +kernel

private def box17503_11_gram1099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1099_run16.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_11_gram1099_run24 : Option (Grid 11) := box17503_11_gram1099_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1099_run24_eq : (box17503_11_gram1099_run16.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_11_gram1099_run24 := by decide +kernel

private theorem box17503_11_gram1099_run : box17503_11_gram1095_right.bind (run row17503Orientation.signs 27 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183867387a140a1a981a081a371a0316480) = box17503_11_gram1099_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183867387a140a1a981a081a371a0316480 box17503_11_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183 box17503_11_gram1099_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052908160819271976161802150652050a85198 box17503_11_gram1099_run16_eq (box17503_11_gram1099_run24_eq)))

def box17503_11_gram1099 : Tree 11 := .close 27 0x90626052908160819271976161802150652050a8519886a7618791a46194608495a397837183867387a140a1a981a081a371a0316480
private theorem box17503_11_gram1099_checked : box17503_11_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1095_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1099_run (by decide +kernel)

def box17503_11_gram1095 : Tree 11 := .split 6 0x86a7504384a1a08140818031 1 10 (186899799350856) box17503_11_gram1096 box17503_11_gram1099
private theorem box17503_11_gram1095_checked : box17503_11_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1094_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1095_run box17503_11_gram1095_left_eq box17503_11_gram1095_right_eq box17503_11_gram1096_checked box17503_11_gram1099_checked

private def box17503_11_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1094_right.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a791a487a184a150a140a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1100_run0 : Option (Grid 11) := box17503_11_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1100_run0_eq : (box17503_11_gram1094_right.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a791a487a184a150a140a1a981a0818031)) = box17503_11_gram1100_run0 := by decide +kernel

private def box17503_11_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1100_run0.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a7))).map Grid.toRows)
private def box17503_11_gram1100_run8 : Option (Grid 11) := box17503_11_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1100_run8_eq : (box17503_11_gram1100_run0.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a7)) = box17503_11_gram1100_run8 := by decide +kernel

private def box17503_11_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1100_run8.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a3))).map Grid.toRows)
private def box17503_11_gram1100_run16 : Option (Grid 11) := box17503_11_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1100_run16_eq : (box17503_11_gram1100_run8.bind (run row17503Orientation.signs 8 0x605260816571618061a8519886a7a6976194608495a3)) = box17503_11_gram1100_run16 := by decide +kernel

private def box17503_11_gram1100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1100_run16.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_11_gram1100_run24 : Option (Grid 11) := box17503_11_gram1100_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1100_run24_eq : (box17503_11_gram1100_run16.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_11_gram1100_run24 := by decide +kernel

private theorem box17503_11_gram1100_run : box17503_11_gram1094_right.bind (run row17503Orientation.signs 27 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a791a487a184a150a140a1a981a0818031) = box17503_11_gram1100_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a791a487a184a150a140a1a981a0818031 box17503_11_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a7 box17503_11_gram1100_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x605260816571618061a8519886a7a6976194608495a3 box17503_11_gram1100_run16_eq (box17503_11_gram1100_run24_eq)))

def box17503_11_gram1100 : Tree 11 := .close 27 0x605260816571618061a8519886a7a6976194608495a360528491648097a875a891a850a886a791a487a184a150a140a1a981a0818031
private theorem box17503_11_gram1100_checked : box17503_11_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1100_run (by decide +kernel)

def box17503_11_gram1094 : Tree 11 := .split 6 0x54a354a153a891a851a454a1 1 8 (126722505192529) box17503_11_gram1095 box17503_11_gram1100
private theorem box17503_11_gram1094_checked : box17503_11_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1092_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1094_run box17503_11_gram1094_left_eq box17503_11_gram1094_right_eq box17503_11_gram1095_checked box17503_11_gram1100_checked

def box17503_11_gram1092 : Tree 11 := .split 22 0x51a49031519891a495a354a19381a94153a8519891a451a44381a371a94191a891a4718387a184a1a981a031 8 10 (-124518222493662) box17503_11_gram1093 box17503_11_gram1094
theorem box17503_11_gram1092_checked : box17503_11_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1054_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1092_run box17503_11_gram1092_left_eq box17503_11_gram1092_right_eq box17503_11_gram1093_checked box17503_11_gram1094_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
