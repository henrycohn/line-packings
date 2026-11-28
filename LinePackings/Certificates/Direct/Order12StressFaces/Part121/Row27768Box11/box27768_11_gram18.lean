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
private def box27768_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram8_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27768_11_gram18_run0 : Option (Grid 12) := box27768_11_gram18_run0Rows.map Grid.ofRows
private theorem box27768_11_gram18_run0_eq : (box27768_11_gram8_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_11_gram18_run0 := by decide +kernel

private theorem box27768_11_gram18_run : box27768_11_gram8_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_11_gram18_run0 :=
  box27768_11_gram18_run0_eq

private def box27768_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram18_run0 0 0 0 5 (96597973334866) false).map Grid.toRows)
private def box27768_11_gram18_left : Option (Grid 12) := box27768_11_gram18_leftRows.map Grid.ofRows
private theorem box27768_11_gram18_left_eq : splitChild? row27768Orientation.signs box27768_11_gram18_run0 0 0 0 5 (96597973334866) false = box27768_11_gram18_left := by decide +kernel

private def box27768_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram18_run0 0 0 0 5 (96597973334866) true).map Grid.toRows)
private def box27768_11_gram18_right : Option (Grid 12) := box27768_11_gram18_rightRows.map Grid.ofRows
private theorem box27768_11_gram18_right_eq : splitChild? row27768Orientation.signs box27768_11_gram18_run0 0 0 0 5 (96597973334866) true = box27768_11_gram18_right := by decide +kernel

private def box27768_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram18_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_11_gram19_run0 : Option (Grid 12) := box27768_11_gram19_run0Rows.map Grid.ofRows
private theorem box27768_11_gram19_run0_eq : (box27768_11_gram18_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_11_gram19_run0 := by decide +kernel

private theorem box27768_11_gram19_run : box27768_11_gram18_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_11_gram19_run0 :=
  box27768_11_gram19_run0_eq

private def box27768_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram19_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27768_11_gram19_left : Option (Grid 12) := box27768_11_gram19_leftRows.map Grid.ofRows
private theorem box27768_11_gram19_left_eq : splitChild? row27768Orientation.signs box27768_11_gram19_run0 0 0 1 2 (73850986329107) false = box27768_11_gram19_left := by decide +kernel

private def box27768_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram19_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27768_11_gram19_right : Option (Grid 12) := box27768_11_gram19_rightRows.map Grid.ofRows
private theorem box27768_11_gram19_right_eq : splitChild? row27768Orientation.signs box27768_11_gram19_run0 0 0 1 2 (73850986329107) true = box27768_11_gram19_right := by decide +kernel

private def box27768_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram19_left.bind (run row27768Orientation.signs 32 0x82b99832827187a181939832827182739253637287a1a271732195409154715470549053753273219540b2649153905373a27642a271a351a2514251532152103210))).map Grid.toRows)
private def box27768_11_gram20_run0 : Option (Grid 12) := box27768_11_gram20_run0Rows.map Grid.ofRows
private theorem box27768_11_gram20_run0_eq : (box27768_11_gram19_left.bind (run row27768Orientation.signs 32 0x82b99832827187a181939832827182739253637287a1a271732195409154715470549053753273219540b2649153905373a27642a271a351a2514251532152103210)) = box27768_11_gram20_run0 := by decide +kernel

private def box27768_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram20_run0.bind (run row27768Orientation.signs 1 0x82b9))).map Grid.toRows)
private def box27768_11_gram20_run32 : Option (Grid 12) := box27768_11_gram20_run32Rows.map Grid.ofRows
private theorem box27768_11_gram20_run32_eq : (box27768_11_gram20_run0.bind (run row27768Orientation.signs 1 0x82b9)) = box27768_11_gram20_run32 := by decide +kernel

private theorem box27768_11_gram20_run : box27768_11_gram19_left.bind (run row27768Orientation.signs 33 0x82b99832827187a181939832827182739253637287a1a271732195409154715470549053753273219540b2649153905373a27642a271a351a2514251532152103210) = box27768_11_gram20_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x82b99832827187a181939832827182739253637287a1a271732195409154715470549053753273219540b2649153905373a27642a271a351a2514251532152103210 box27768_11_gram20_run0_eq (box27768_11_gram20_run32_eq)

private def box27768_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram20_run32 0 0 0 5 (85435659266182) false).map Grid.toRows)
private def box27768_11_gram20_left : Option (Grid 12) := box27768_11_gram20_leftRows.map Grid.ofRows
private theorem box27768_11_gram20_left_eq : splitChild? row27768Orientation.signs box27768_11_gram20_run32 0 0 0 5 (85435659266182) false = box27768_11_gram20_left := by decide +kernel

private def box27768_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram20_run32 0 0 0 5 (85435659266182) true).map Grid.toRows)
private def box27768_11_gram20_right : Option (Grid 12) := box27768_11_gram20_rightRows.map Grid.ofRows
private theorem box27768_11_gram20_right_eq : splitChild? row27768Orientation.signs box27768_11_gram20_run32 0 0 0 5 (85435659266182) true = box27768_11_gram20_right := by decide +kernel

private def box27768_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram20_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173219540b285b2647154b5938593a983925390536372b362a3526352a1529832753240514231a3217321532143509250325095405210))).map Grid.toRows)
private def box27768_11_gram21_run0 : Option (Grid 12) := box27768_11_gram21_run0Rows.map Grid.ofRows
private theorem box27768_11_gram21_run0_eq : (box27768_11_gram20_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173219540b285b2647154b5938593a983925390536372b362a3526352a1529832753240514231a3217321532143509250325095405210)) = box27768_11_gram21_run0 := by decide +kernel

private def box27768_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram21_run0.bind (run row27768Orientation.signs 5 0xb3a8b365b593ba926372))).map Grid.toRows)
private def box27768_11_gram21_run32 : Option (Grid 12) := box27768_11_gram21_run32Rows.map Grid.ofRows
private theorem box27768_11_gram21_run32_eq : (box27768_11_gram21_run0.bind (run row27768Orientation.signs 5 0xb3a8b365b593ba926372)) = box27768_11_gram21_run32 := by decide +kernel

private theorem box27768_11_gram21_run : box27768_11_gram20_left.bind (run row27768Orientation.signs 37 0xb3a8b365b593ba926372b362a952a3527632a27173219540b285b2647154b5938593a983925390536372b362a3526352a1529832753240514231a3217321532143509250325095405210) = box27768_11_gram21_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xb3a8b365b593ba926372b362a952a3527632a27173219540b285b2647154b5938593a983925390536372b362a3526352a1529832753240514231a3217321532143509250325095405210 box27768_11_gram21_run0_eq (box27768_11_gram21_run32_eq)

def box27768_11_gram21 : Tree 12 := .close 37 0xb3a8b365b593ba926372b362a952a3527632a27173219540b285b2647154b5938593a983925390536372b362a3526352a1529832753240514231a3217321532143509250325095405210
private theorem box27768_11_gram21_checked : box27768_11_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram21_run (by decide +kernel)

private def box27768_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram20_right.bind (run row27768Orientation.signs 24 0xb4909540a98392539053b06287a1a32195408193905360727021b264b0649154b4926352605240514231435091509540))).map Grid.toRows)
private def box27768_11_gram22_run0 : Option (Grid 12) := box27768_11_gram22_run0Rows.map Grid.ofRows
private theorem box27768_11_gram22_run0_eq : (box27768_11_gram20_right.bind (run row27768Orientation.signs 24 0xb4909540a98392539053b06287a1a32195408193905360727021b264b0649154b4926352605240514231435091509540)) = box27768_11_gram22_run0 := by decide +kernel

private theorem box27768_11_gram22_run : box27768_11_gram20_right.bind (run row27768Orientation.signs 24 0xb4909540a98392539053b06287a1a32195408193905360727021b264b0649154b4926352605240514231435091509540) = box27768_11_gram22_run0 :=
  box27768_11_gram22_run0_eq

private def box27768_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram22_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27768_11_gram22_left : Option (Grid 12) := box27768_11_gram22_leftRows.map Grid.ofRows
private theorem box27768_11_gram22_left_eq : splitChild? row27768Orientation.signs box27768_11_gram22_run0 0 0 1 2 (65791817008439) false = box27768_11_gram22_left := by decide +kernel

private def box27768_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram22_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27768_11_gram22_right : Option (Grid 12) := box27768_11_gram22_rightRows.map Grid.ofRows
private theorem box27768_11_gram22_right_eq : splitChild? row27768Orientation.signs box27768_11_gram22_run0 0 0 1 2 (65791817008439) true = box27768_11_gram22_right := by decide +kernel

private def box27768_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram22_left.bind (run row27768Orientation.signs 32 0xb764b783b362763287a1b28182717321b490b140b3a882b6b0647154b19386739053ba92647263726072b362a952a3526352a152604276327532a2714251732153217021925052103210))).map Grid.toRows)
private def box27768_11_gram23_run0 : Option (Grid 12) := box27768_11_gram23_run0Rows.map Grid.ofRows
private theorem box27768_11_gram23_run0_eq : (box27768_11_gram22_left.bind (run row27768Orientation.signs 32 0xb764b783b362763287a1b28182717321b490b140b3a882b6b0647154b19386739053ba92647263726072b362a952a3526352a152604276327532a2714251732153217021925052103210)) = box27768_11_gram23_run0 := by decide +kernel

private def box27768_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram23_run0.bind (run row27768Orientation.signs 5 0xb764b783b362763287a1))).map Grid.toRows)
private def box27768_11_gram23_run32 : Option (Grid 12) := box27768_11_gram23_run32Rows.map Grid.ofRows
private theorem box27768_11_gram23_run32_eq : (box27768_11_gram23_run0.bind (run row27768Orientation.signs 5 0xb764b783b362763287a1)) = box27768_11_gram23_run32 := by decide +kernel

private theorem box27768_11_gram23_run : box27768_11_gram22_left.bind (run row27768Orientation.signs 37 0xb764b783b362763287a1b28182717321b490b140b3a882b6b0647154b19386739053ba92647263726072b362a952a3526352a152604276327532a2714251732153217021925052103210) = box27768_11_gram23_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xb764b783b362763287a1b28182717321b490b140b3a882b6b0647154b19386739053ba92647263726072b362a952a3526352a152604276327532a2714251732153217021925052103210 box27768_11_gram23_run0_eq (box27768_11_gram23_run32_eq)

def box27768_11_gram23 : Tree 12 := .close 37 0xb764b783b362763287a1b28182717321b490b140b3a882b6b0647154b19386739053ba92647263726072b362a952a3526352a152604276327532a2714251732153217021925052103210
private theorem box27768_11_gram23_checked : box27768_11_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram23_run (by decide +kernel)

private def box27768_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram22_right.bind (run row27768Orientation.signs 32 0xb742b781b2818271b49082b6b176b265b065b2647154b593b193b783b08386739053b792b3626352615260529742b342763275324251732153218021925052103210))).map Grid.toRows)
private def box27768_11_gram24_run0 : Option (Grid 12) := box27768_11_gram24_run0Rows.map Grid.ofRows
private theorem box27768_11_gram24_run0_eq : (box27768_11_gram22_right.bind (run row27768Orientation.signs 32 0xb742b781b2818271b49082b6b176b265b065b2647154b593b193b783b08386739053b792b3626352615260529742b342763275324251732153218021925052103210)) = box27768_11_gram24_run0 := by decide +kernel

private def box27768_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram24_run0.bind (run row27768Orientation.signs 1 0xb742))).map Grid.toRows)
private def box27768_11_gram24_run32 : Option (Grid 12) := box27768_11_gram24_run32Rows.map Grid.ofRows
private theorem box27768_11_gram24_run32_eq : (box27768_11_gram24_run0.bind (run row27768Orientation.signs 1 0xb742)) = box27768_11_gram24_run32 := by decide +kernel

private theorem box27768_11_gram24_run : box27768_11_gram22_right.bind (run row27768Orientation.signs 33 0xb742b781b2818271b49082b6b176b265b065b2647154b593b193b783b08386739053b792b3626352615260529742b342763275324251732153218021925052103210) = box27768_11_gram24_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0xb742b781b2818271b49082b6b176b265b065b2647154b593b193b783b08386739053b792b3626352615260529742b342763275324251732153218021925052103210 box27768_11_gram24_run0_eq (box27768_11_gram24_run32_eq)

def box27768_11_gram24 : Tree 12 := .close 33 0xb742b781b2818271b49082b6b176b265b065b2647154b593b193b783b08386739053b792b3626352615260529742b342763275324251732153218021925052103210
private theorem box27768_11_gram24_checked : box27768_11_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram24_run (by decide +kernel)

def box27768_11_gram22 : Tree 12 := .split 24 0xb4909540a98392539053b06287a1a32195408193905360727021b264b0649154b4926352605240514231435091509540 1 2 (65791817008439) box27768_11_gram23 box27768_11_gram24
private theorem box27768_11_gram22_checked : box27768_11_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram22_run box27768_11_gram22_left_eq box27768_11_gram22_right_eq box27768_11_gram23_checked box27768_11_gram24_checked

def box27768_11_gram20 : Tree 12 := .split 33 0x82b99832827187a181939832827182739253637287a1a271732195409154715470549053753273219540b2649153905373a27642a271a351a2514251532152103210 0 5 (85435659266182) box27768_11_gram21 box27768_11_gram22
private theorem box27768_11_gram20_checked : box27768_11_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram20_run box27768_11_gram20_left_eq box27768_11_gram20_right_eq box27768_11_gram21_checked box27768_11_gram22_checked

private def box27768_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram19_right.bind (run row27768Orientation.signs 19 0x905373219540715490536372753273219540905373a2a32195407642a271a251532152103210))).map Grid.toRows)
private def box27768_11_gram25_run0 : Option (Grid 12) := box27768_11_gram25_run0Rows.map Grid.ofRows
private theorem box27768_11_gram25_run0_eq : (box27768_11_gram19_right.bind (run row27768Orientation.signs 19 0x905373219540715490536372753273219540905373a2a32195407642a271a251532152103210)) = box27768_11_gram25_run0 := by decide +kernel

private theorem box27768_11_gram25_run : box27768_11_gram19_right.bind (run row27768Orientation.signs 19 0x905373219540715490536372753273219540905373a2a32195407642a271a251532152103210) = box27768_11_gram25_run0 :=
  box27768_11_gram25_run0_eq

private def box27768_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram25_run0 0 0 0 5 (85435659266182) false).map Grid.toRows)
private def box27768_11_gram25_left : Option (Grid 12) := box27768_11_gram25_leftRows.map Grid.ofRows
private theorem box27768_11_gram25_left_eq : splitChild? row27768Orientation.signs box27768_11_gram25_run0 0 0 0 5 (85435659266182) false = box27768_11_gram25_left := by decide +kernel

private def box27768_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram25_run0 0 0 0 5 (85435659266182) true).map Grid.toRows)
private def box27768_11_gram25_right : Option (Grid 12) := box27768_11_gram25_rightRows.map Grid.ofRows
private theorem box27768_11_gram25_right_eq : splitChild? row27768Orientation.signs box27768_11_gram25_run0 0 0 0 5 (85435659266182) true = box27768_11_gram25_right := by decide +kernel

private def box27768_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram25_left.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640954087a181939053b492607298329250915095407154705482739053753287a173219540b2647154905363526042753240514231732143503250954053105210))).map Grid.toRows)
private def box27768_11_gram26_run0 : Option (Grid 12) := box27768_11_gram26_run0Rows.map Grid.ofRows
private theorem box27768_11_gram26_run0_eq : (box27768_11_gram25_left.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640954087a181939053b492607298329250915095407154705482739053753287a173219540b2647154905363526042753240514231732143503250954053105210)) = box27768_11_gram26_run0 := by decide +kernel

private def box27768_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram26_run0.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640))).map Grid.toRows)
private def box27768_11_gram26_run32 : Option (Grid 12) := box27768_11_gram26_run32Rows.map Grid.ofRows
private theorem box27768_11_gram26_run32_eq : (box27768_11_gram26_run0.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640)) = box27768_11_gram26_run32 := by decide +kernel

private def box27768_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram26_run32.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a1827173219650))).map Grid.toRows)
private def box27768_11_gram26_run64 : Option (Grid 12) := box27768_11_gram26_run64Rows.map Grid.ofRows
private theorem box27768_11_gram26_run64_eq : (box27768_11_gram26_run32.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a1827173219650)) = box27768_11_gram26_run64 := by decide +kernel

private def box27768_11_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram26_run64.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b06298327632))).map Grid.toRows)
private def box27768_11_gram26_run96 : Option (Grid 12) := box27768_11_gram26_run96Rows.map Grid.ofRows
private theorem box27768_11_gram26_run96_eq : (box27768_11_gram26_run64.bind (run row27768Orientation.signs 32 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b06298327632)) = box27768_11_gram26_run96 := by decide +kernel

private def box27768_11_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram26_run96.bind (run row27768Orientation.signs 11 0x21b8b18782b6b176b265b7647154b5938193b2838673))).map Grid.toRows)
private def box27768_11_gram26_run128 : Option (Grid 12) := box27768_11_gram26_run128Rows.map Grid.ofRows
private theorem box27768_11_gram26_run128_eq : (box27768_11_gram26_run96.bind (run row27768Orientation.signs 11 0x21b8b18782b6b176b265b7647154b5938193b2838673)) = box27768_11_gram26_run128 := by decide +kernel

private theorem box27768_11_gram26_run : box27768_11_gram25_left.bind (run row27768Orientation.signs 139 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640954087a181939053b492607298329250915095407154705482739053753287a173219540b2647154905363526042753240514231732143503250954053105210) = box27768_11_gram26_run128 :=
  run_from_eq row27768Orientation.signs 32 107 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640954087a181939053b492607298329250915095407154705482739053753287a173219540b2647154905363526042753240514231732143503250954053105210 box27768_11_gram26_run0_eq (run_from_eq row27768Orientation.signs 32 75 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640 box27768_11_gram26_run32_eq (run_from_eq row27768Orientation.signs 32 43 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a1827173219650 box27768_11_gram26_run64_eq (run_from_eq row27768Orientation.signs 32 11 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b06298327632 box27768_11_gram26_run96_eq (box27768_11_gram26_run128_eq))))

def box27768_11_gram26 : Tree 12 := .close 139 0x21b8b18782b6b176b265b7647154b5938193b28386735263b36298327632753287a1b781b28182717321b49092503250615086b996b8638782b6b285b165b764b593b1938193b083867352636053b362b062983276326132803287a1827196506350615086b996b8638782b6b285b593859381938093867360536072b36298327632827186b982b963879832763287a182717321965063509250954086b96387715470548193867392539053607298327632753287a18271732186b99154715470548193983275328271732196506350925091509640954087a181939053b492607298329250915095407154705482739053753287a173219540b2647154905363526042753240514231732143503250954053105210
private theorem box27768_11_gram26_checked : box27768_11_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram26_run (by decide +kernel)

private def box27768_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram25_right.bind (run row27768Orientation.signs 32 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b064915471548673827392539053b492b0627642753287a173219650645063504350925096409540b26471549253905363526052604275324251405142314350954053105210))).map Grid.toRows)
private def box27768_11_gram27_run0 : Option (Grid 12) := box27768_11_gram27_run0Rows.map Grid.ofRows
private theorem box27768_11_gram27_run0_eq : (box27768_11_gram25_right.bind (run row27768Orientation.signs 32 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b064915471548673827392539053b492b0627642753287a173219650645063504350925096409540b26471549253905363526052604275324251405142314350954053105210)) = box27768_11_gram27_run0 := by decide +kernel

private def box27768_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram27_run0.bind (run row27768Orientation.signs 32 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b06491547154))).map Grid.toRows)
private def box27768_11_gram27_run32 : Option (Grid 12) := box27768_11_gram27_run32Rows.map Grid.ofRows
private theorem box27768_11_gram27_run32_eq : (box27768_11_gram27_run0.bind (run row27768Orientation.signs 32 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b06491547154)) = box27768_11_gram27_run32 := by decide +kernel

private def box27768_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram27_run32.bind (run row27768Orientation.signs 20 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b140))).map Grid.toRows)
private def box27768_11_gram27_run64 : Option (Grid 12) := box27768_11_gram27_run64Rows.map Grid.ofRows
private theorem box27768_11_gram27_run64_eq : (box27768_11_gram27_run32.bind (run row27768Orientation.signs 20 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b140)) = box27768_11_gram27_run64 := by decide +kernel

private theorem box27768_11_gram27_run : box27768_11_gram25_right.bind (run row27768Orientation.signs 84 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b064915471548673827392539053b492b0627642753287a173219650645063504350925096409540b26471549253905363526052604275324251405142314350954053105210) = box27768_11_gram27_run64 :=
  run_from_eq row27768Orientation.signs 32 52 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b064915471548673827392539053b492b0627642753287a173219650645063504350925096409540b26471549253905363526052604275324251405142314350954053105210 box27768_11_gram27_run0_eq (run_from_eq row27768Orientation.signs 32 20 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b06491547154 box27768_11_gram27_run32_eq (box27768_11_gram27_run64_eq))

def box27768_11_gram27 : Tree 12 := .close 84 0x82b6b26586b4b5938493b28386738273b3627632843287a182a1b281a27182717321b4909540b14086b963b982b998b6b29696b4b0647154b1938193b083867392539053b342983276327532803287a17321b490965092509150954098b682b6b296b064915471548673827392539053b492b0627642753287a173219650645063504350925096409540b26471549253905363526052604275324251405142314350954053105210
private theorem box27768_11_gram27_checked : box27768_11_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram27_run (by decide +kernel)

def box27768_11_gram25 : Tree 12 := .split 19 0x905373219540715490536372753273219540905373a2a32195407642a271a251532152103210 0 5 (85435659266182) box27768_11_gram26 box27768_11_gram27
private theorem box27768_11_gram25_checked : box27768_11_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram25_run box27768_11_gram25_left_eq box27768_11_gram25_right_eq box27768_11_gram26_checked box27768_11_gram27_checked

def box27768_11_gram19 : Tree 12 := .split 1 0x4051 1 2 (73850986329107) box27768_11_gram20 box27768_11_gram25
private theorem box27768_11_gram19_checked : box27768_11_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram19_run box27768_11_gram19_left_eq box27768_11_gram19_right_eq box27768_11_gram20_checked box27768_11_gram25_checked

private def box27768_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram18_right.bind (run row27768Orientation.signs 13 0x9053637273217354753273a1a3214350a271a251405153105210))).map Grid.toRows)
private def box27768_11_gram28_run0 : Option (Grid 12) := box27768_11_gram28_run0Rows.map Grid.ofRows
private theorem box27768_11_gram28_run0_eq : (box27768_11_gram18_right.bind (run row27768Orientation.signs 13 0x9053637273217354753273a1a3214350a271a251405153105210)) = box27768_11_gram28_run0 := by decide +kernel

private theorem box27768_11_gram28_run : box27768_11_gram18_right.bind (run row27768Orientation.signs 13 0x9053637273217354753273a1a3214350a271a251405153105210) = box27768_11_gram28_run0 :=
  box27768_11_gram28_run0_eq

private def box27768_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram28_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27768_11_gram28_left : Option (Grid 12) := box27768_11_gram28_leftRows.map Grid.ofRows
private theorem box27768_11_gram28_left_eq : splitChild? row27768Orientation.signs box27768_11_gram28_run0 0 0 1 2 (73850986329107) false = box27768_11_gram28_left := by decide +kernel

private def box27768_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram28_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27768_11_gram28_right : Option (Grid 12) := box27768_11_gram28_rightRows.map Grid.ofRows
private theorem box27768_11_gram28_right_eq : splitChild? row27768Orientation.signs box27768_11_gram28_run0 0 0 1 2 (73850986329107) true = box27768_11_gram28_right := by decide +kernel

private def box27768_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram28_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a054a032a2713210))).map Grid.toRows)
private def box27768_11_gram29_run0 : Option (Grid 12) := box27768_11_gram29_run0Rows.map Grid.ofRows
private theorem box27768_11_gram29_run0_eq : (box27768_11_gram28_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a054a032a2713210)) = box27768_11_gram29_run0 := by decide +kernel

private theorem box27768_11_gram29_run : box27768_11_gram28_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a054a032a2713210) = box27768_11_gram29_run0 :=
  box27768_11_gram29_run0_eq

private def box27768_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram29_run0 0 0 0 5 (107760287403550) false).map Grid.toRows)
private def box27768_11_gram29_left : Option (Grid 12) := box27768_11_gram29_leftRows.map Grid.ofRows
private theorem box27768_11_gram29_left_eq : splitChild? row27768Orientation.signs box27768_11_gram29_run0 0 0 0 5 (107760287403550) false = box27768_11_gram29_left := by decide +kernel

private def box27768_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram29_run0 0 0 0 5 (107760287403550) true).map Grid.toRows)
private def box27768_11_gram29_right : Option (Grid 12) := box27768_11_gram29_rightRows.map Grid.ofRows
private theorem box27768_11_gram29_right_eq : splitChild? row27768Orientation.signs box27768_11_gram29_run0 0 0 0 5 (107760287403550) true = box27768_11_gram29_right := by decide +kernel

private def box27768_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram29_left.bind (run row27768Orientation.signs 32 0x915481939053983287a182a1a271925095407154819390539832753291547321925091509540905343509540b2649053635261527642405142314350954053105210))).map Grid.toRows)
private def box27768_11_gram30_run0 : Option (Grid 12) := box27768_11_gram30_run0Rows.map Grid.ofRows
private theorem box27768_11_gram30_run0_eq : (box27768_11_gram29_left.bind (run row27768Orientation.signs 32 0x915481939053983287a182a1a271925095407154819390539832753291547321925091509540905343509540b2649053635261527642405142314350954053105210)) = box27768_11_gram30_run0 := by decide +kernel

private def box27768_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram30_run0.bind (run row27768Orientation.signs 1 0x9154))).map Grid.toRows)
private def box27768_11_gram30_run32 : Option (Grid 12) := box27768_11_gram30_run32Rows.map Grid.ofRows
private theorem box27768_11_gram30_run32_eq : (box27768_11_gram30_run0.bind (run row27768Orientation.signs 1 0x9154)) = box27768_11_gram30_run32 := by decide +kernel

private theorem box27768_11_gram30_run : box27768_11_gram29_left.bind (run row27768Orientation.signs 33 0x915481939053983287a182a1a271925095407154819390539832753291547321925091509540905343509540b2649053635261527642405142314350954053105210) = box27768_11_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x915481939053983287a182a1a271925095407154819390539832753291547321925091509540905343509540b2649053635261527642405142314350954053105210 box27768_11_gram30_run0_eq (box27768_11_gram30_run32_eq)

private def box27768_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram30_run32 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27768_11_gram30_left : Option (Grid 12) := box27768_11_gram30_leftRows.map Grid.ofRows
private theorem box27768_11_gram30_left_eq : splitChild? row27768Orientation.signs box27768_11_gram30_run32 0 0 1 2 (65791817008439) false = box27768_11_gram30_left := by decide +kernel

private def box27768_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram30_run32 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27768_11_gram30_right : Option (Grid 12) := box27768_11_gram30_rightRows.map Grid.ofRows
private theorem box27768_11_gram30_right_eq : splitChild? row27768Orientation.signs box27768_11_gram30_run32 0 0 1 2 (65791817008439) true = box27768_11_gram30_right := by decide +kernel

private def box27768_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram30_left.bind (run row27768Orientation.signs 25 0xb3a8ba65b365b593b362a352b281a2718271a62182b671548673b162635261527632753287a1a27173216321532152103210))).map Grid.toRows)
private def box27768_11_gram31_run0 : Option (Grid 12) := box27768_11_gram31_run0Rows.map Grid.ofRows
private theorem box27768_11_gram31_run0_eq : (box27768_11_gram30_left.bind (run row27768Orientation.signs 25 0xb3a8ba65b365b593b362a352b281a2718271a62182b671548673b162635261527632753287a1a27173216321532152103210)) = box27768_11_gram31_run0 := by decide +kernel

private theorem box27768_11_gram31_run : box27768_11_gram30_left.bind (run row27768Orientation.signs 25 0xb3a8ba65b365b593b362a352b281a2718271a62182b671548673b162635261527632753287a1a27173216321532152103210) = box27768_11_gram31_run0 :=
  box27768_11_gram31_run0_eq

def box27768_11_gram31 : Tree 12 := .close 25 0xb3a8ba65b365b593b362a352b281a2718271a62182b671548673b162635261527632753287a1a27173216321532152103210
private theorem box27768_11_gram31_checked : box27768_11_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram31_run (by decide +kernel)

private def box27768_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram30_right.bind (run row27768Orientation.signs 32 0xb187b176b764b193b783b362b34287a1b281827176216321b4906450435082b6b26471548193b08386739053b162b06263526152605273426342604298327632753287a182714251732153218021925052103210))).map Grid.toRows)
private def box27768_11_gram32_run0 : Option (Grid 12) := box27768_11_gram32_run0Rows.map Grid.ofRows
private theorem box27768_11_gram32_run0_eq : (box27768_11_gram30_right.bind (run row27768Orientation.signs 32 0xb187b176b764b193b783b362b34287a1b281827176216321b4906450435082b6b26471548193b08386739053b162b06263526152605273426342604298327632753287a182714251732153218021925052103210)) = box27768_11_gram32_run0 := by decide +kernel

private def box27768_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram32_run0.bind (run row27768Orientation.signs 10 0xb187b176b764b193b783b362b34287a1b2818271))).map Grid.toRows)
private def box27768_11_gram32_run32 : Option (Grid 12) := box27768_11_gram32_run32Rows.map Grid.ofRows
private theorem box27768_11_gram32_run32_eq : (box27768_11_gram32_run0.bind (run row27768Orientation.signs 10 0xb187b176b764b193b783b362b34287a1b2818271)) = box27768_11_gram32_run32 := by decide +kernel

private theorem box27768_11_gram32_run : box27768_11_gram30_right.bind (run row27768Orientation.signs 42 0xb187b176b764b193b783b362b34287a1b281827176216321b4906450435082b6b26471548193b08386739053b162b06263526152605273426342604298327632753287a182714251732153218021925052103210) = box27768_11_gram32_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0xb187b176b764b193b783b362b34287a1b281827176216321b4906450435082b6b26471548193b08386739053b162b06263526152605273426342604298327632753287a182714251732153218021925052103210 box27768_11_gram32_run0_eq (box27768_11_gram32_run32_eq)

def box27768_11_gram32 : Tree 12 := .close 42 0xb187b176b764b193b783b362b34287a1b281827176216321b4906450435082b6b26471548193b08386739053b162b06263526152605273426342604298327632753287a182714251732153218021925052103210
private theorem box27768_11_gram32_checked : box27768_11_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram32_run (by decide +kernel)

def box27768_11_gram30 : Tree 12 := .split 33 0x915481939053983287a182a1a271925095407154819390539832753291547321925091509540905343509540b2649053635261527642405142314350954053105210 1 2 (65791817008439) box27768_11_gram31 box27768_11_gram32
private theorem box27768_11_gram30_checked : box27768_11_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram30_run box27768_11_gram30_left_eq box27768_11_gram30_right_eq box27768_11_gram31_checked box27768_11_gram32_checked

private def box27768_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram29_right.bind (run row27768Orientation.signs 3 0x905376425310))).map Grid.toRows)
private def box27768_11_gram33_run0 : Option (Grid 12) := box27768_11_gram33_run0Rows.map Grid.ofRows
private theorem box27768_11_gram33_run0_eq : (box27768_11_gram29_right.bind (run row27768Orientation.signs 3 0x905376425310)) = box27768_11_gram33_run0 := by decide +kernel

private theorem box27768_11_gram33_run : box27768_11_gram29_right.bind (run row27768Orientation.signs 3 0x905376425310) = box27768_11_gram33_run0 :=
  box27768_11_gram33_run0_eq

private def box27768_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram33_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27768_11_gram33_left : Option (Grid 12) := box27768_11_gram33_leftRows.map Grid.ofRows
private theorem box27768_11_gram33_left_eq : splitChild? row27768Orientation.signs box27768_11_gram33_run0 0 0 1 2 (65791817008439) false = box27768_11_gram33_left := by decide +kernel

private def box27768_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram33_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27768_11_gram33_right : Option (Grid 12) := box27768_11_gram33_rightRows.map Grid.ofRows
private theorem box27768_11_gram33_right_eq : splitChild? row27768Orientation.signs box27768_11_gram33_run0 0 0 1 2 (65791817008439) true = box27768_11_gram33_right := by decide +kernel

private def box27768_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram33_left.bind (run row27768Orientation.signs 25 0x81628132826186b996b898b682b6983282a18671a27176219650964071549253905361526052753273215321954052103210))).map Grid.toRows)
private def box27768_11_gram34_run0 : Option (Grid 12) := box27768_11_gram34_run0Rows.map Grid.ofRows
private theorem box27768_11_gram34_run0_eq : (box27768_11_gram33_left.bind (run row27768Orientation.signs 25 0x81628132826186b996b898b682b6983282a18671a27176219650964071549253905361526052753273215321954052103210)) = box27768_11_gram34_run0 := by decide +kernel

private theorem box27768_11_gram34_run : box27768_11_gram33_left.bind (run row27768Orientation.signs 25 0x81628132826186b996b898b682b6983282a18671a27176219650964071549253905361526052753273215321954052103210) = box27768_11_gram34_run0 :=
  box27768_11_gram34_run0_eq

def box27768_11_gram34 : Tree 12 := .close 25 0x81628132826186b996b898b682b6983282a18671a27176219650964071549253905361526052753273215321954052103210
private theorem box27768_11_gram34_checked : box27768_11_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram34_run (by decide +kernel)

private def box27768_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram33_right.bind (run row27768Orientation.signs 19 0x826186b996b898b6983282a18671a27176219650964071549253615260527532732152103210))).map Grid.toRows)
private def box27768_11_gram35_run0 : Option (Grid 12) := box27768_11_gram35_run0Rows.map Grid.ofRows
private theorem box27768_11_gram35_run0_eq : (box27768_11_gram33_right.bind (run row27768Orientation.signs 19 0x826186b996b898b6983282a18671a27176219650964071549253615260527532732152103210)) = box27768_11_gram35_run0 := by decide +kernel

private theorem box27768_11_gram35_run : box27768_11_gram33_right.bind (run row27768Orientation.signs 19 0x826186b996b898b6983282a18671a27176219650964071549253615260527532732152103210) = box27768_11_gram35_run0 :=
  box27768_11_gram35_run0_eq

def box27768_11_gram35 : Tree 12 := .close 19 0x826186b996b898b6983282a18671a27176219650964071549253615260527532732152103210
private theorem box27768_11_gram35_checked : box27768_11_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram35_run (by decide +kernel)

def box27768_11_gram33 : Tree 12 := .split 3 0x905376425310 1 2 (65791817008439) box27768_11_gram34 box27768_11_gram35
private theorem box27768_11_gram33_checked : box27768_11_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram33_run box27768_11_gram33_left_eq box27768_11_gram33_right_eq box27768_11_gram34_checked box27768_11_gram35_checked

def box27768_11_gram29 : Tree 12 := .split 11 0x87a1872182a1823080a3a321a021a054a032a2713210 0 5 (107760287403550) box27768_11_gram30 box27768_11_gram33
private theorem box27768_11_gram29_checked : box27768_11_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram29_run box27768_11_gram29_left_eq box27768_11_gram29_right_eq box27768_11_gram30_checked box27768_11_gram33_checked

private def box27768_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram28_right.bind (run row27768Orientation.signs 4 0x4251732152103210))).map Grid.toRows)
private def box27768_11_gram36_run0 : Option (Grid 12) := box27768_11_gram36_run0Rows.map Grid.ofRows
private theorem box27768_11_gram36_run0_eq : (box27768_11_gram28_right.bind (run row27768Orientation.signs 4 0x4251732152103210)) = box27768_11_gram36_run0 := by decide +kernel

private theorem box27768_11_gram36_run : box27768_11_gram28_right.bind (run row27768Orientation.signs 4 0x4251732152103210) = box27768_11_gram36_run0 :=
  box27768_11_gram36_run0_eq

private def box27768_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram36_run0 0 0 0 5 (107760287403550) false).map Grid.toRows)
private def box27768_11_gram36_left : Option (Grid 12) := box27768_11_gram36_leftRows.map Grid.ofRows
private theorem box27768_11_gram36_left_eq : splitChild? row27768Orientation.signs box27768_11_gram36_run0 0 0 0 5 (107760287403550) false = box27768_11_gram36_left := by decide +kernel

private def box27768_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram36_run0 0 0 0 5 (107760287403550) true).map Grid.toRows)
private def box27768_11_gram36_right : Option (Grid 12) := box27768_11_gram36_rightRows.map Grid.ofRows
private theorem box27768_11_gram36_right_eq : splitChild? row27768Orientation.signs box27768_11_gram36_run0 0 0 0 5 (107760287403550) true = box27768_11_gram36_right := by decide +kernel

private def box27768_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram36_left.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b490965096409540b496b296b064827392539053b492b062764287a182717321965064506350435096409540b264715492539053605260427532405142314350954053105210))).map Grid.toRows)
private def box27768_11_gram37_run0 : Option (Grid 12) := box27768_11_gram37_run0Rows.map Grid.ofRows
private theorem box27768_11_gram37_run0_eq : (box27768_11_gram36_left.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b490965096409540b496b296b064827392539053b492b062764287a182717321965064506350435096409540b264715492539053605260427532405142314350954053105210)) = box27768_11_gram37_run0 := by decide +kernel

private def box27768_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram37_run0.bind (run row27768Orientation.signs 27 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b49096509640))).map Grid.toRows)
private def box27768_11_gram37_run32 : Option (Grid 12) := box27768_11_gram37_run32Rows.map Grid.ofRows
private theorem box27768_11_gram37_run32_eq : (box27768_11_gram37_run0.bind (run row27768Orientation.signs 27 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b49096509640)) = box27768_11_gram37_run32 := by decide +kernel

private theorem box27768_11_gram37_run : box27768_11_gram36_left.bind (run row27768Orientation.signs 59 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b490965096409540b496b296b064827392539053b492b062764287a182717321965064506350435096409540b264715492539053605260427532405142314350954053105210) = box27768_11_gram37_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b490965096409540b496b296b064827392539053b492b062764287a182717321965064506350435096409540b264715492539053605260427532405142314350954053105210 box27768_11_gram37_run0_eq (box27768_11_gram37_run32_eq)

def box27768_11_gram37 : Tree 12 := .close 59 0x32b8b3a882b6ba65b265b364b5938673a653b243b3427632a321b49086b963b9b296b065b593b083b34298328032a271b490965096409540b496b296b064827392539053b492b062764287a182717321965064506350435096409540b264715492539053605260427532405142314350954053105210
private theorem box27768_11_gram37_checked : box27768_11_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram37_run (by decide +kernel)

private def box27768_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram36_right.bind (run row27768Orientation.signs 7 0x9053954090539540905340515310))).map Grid.toRows)
private def box27768_11_gram38_run0 : Option (Grid 12) := box27768_11_gram38_run0Rows.map Grid.ofRows
private theorem box27768_11_gram38_run0_eq : (box27768_11_gram36_right.bind (run row27768Orientation.signs 7 0x9053954090539540905340515310)) = box27768_11_gram38_run0 := by decide +kernel

private theorem box27768_11_gram38_run : box27768_11_gram36_right.bind (run row27768Orientation.signs 7 0x9053954090539540905340515310) = box27768_11_gram38_run0 :=
  box27768_11_gram38_run0_eq

private def box27768_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram38_run0 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27768_11_gram38_left : Option (Grid 12) := box27768_11_gram38_leftRows.map Grid.ofRows
private theorem box27768_11_gram38_left_eq : splitChild? row27768Orientation.signs box27768_11_gram38_run0 0 0 1 2 (81910155649775) false = box27768_11_gram38_left := by decide +kernel

private def box27768_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram38_run0 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27768_11_gram38_right : Option (Grid 12) := box27768_11_gram38_rightRows.map Grid.ofRows
private theorem box27768_11_gram38_right_eq : splitChild? row27768Orientation.signs box27768_11_gram38_run0 0 0 1 2 (81910155649775) true = box27768_11_gram38_right := by decide +kernel

private def box27768_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram38_left.bind (run row27768Orientation.signs 24 0x826186b996b898b686738273983287a182a1a27176217321632196509640715492536152605275328231732152103210))).map Grid.toRows)
private def box27768_11_gram39_run0 : Option (Grid 12) := box27768_11_gram39_run0Rows.map Grid.ofRows
private theorem box27768_11_gram39_run0_eq : (box27768_11_gram38_left.bind (run row27768Orientation.signs 24 0x826186b996b898b686738273983287a182a1a27176217321632196509640715492536152605275328231732152103210)) = box27768_11_gram39_run0 := by decide +kernel

private theorem box27768_11_gram39_run : box27768_11_gram38_left.bind (run row27768Orientation.signs 24 0x826186b996b898b686738273983287a182a1a27176217321632196509640715492536152605275328231732152103210) = box27768_11_gram39_run0 :=
  box27768_11_gram39_run0_eq

def box27768_11_gram39 : Tree 12 := .close 24 0x826186b996b898b686738273983287a182a1a27176217321632196509640715492536152605275328231732152103210
private theorem box27768_11_gram39_checked : box27768_11_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram39_run (by decide +kernel)

private def box27768_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram38_right.bind (run row27768Orientation.signs 28 0x81628132826186b998b686738273983287a17621732163219650964071549253615260526042753282a1a251425182317321954052103210))).map Grid.toRows)
private def box27768_11_gram40_run0 : Option (Grid 12) := box27768_11_gram40_run0Rows.map Grid.ofRows
private theorem box27768_11_gram40_run0_eq : (box27768_11_gram38_right.bind (run row27768Orientation.signs 28 0x81628132826186b998b686738273983287a17621732163219650964071549253615260526042753282a1a251425182317321954052103210)) = box27768_11_gram40_run0 := by decide +kernel

private theorem box27768_11_gram40_run : box27768_11_gram38_right.bind (run row27768Orientation.signs 28 0x81628132826186b998b686738273983287a17621732163219650964071549253615260526042753282a1a251425182317321954052103210) = box27768_11_gram40_run0 :=
  box27768_11_gram40_run0_eq

def box27768_11_gram40 : Tree 12 := .close 28 0x81628132826186b998b686738273983287a17621732163219650964071549253615260526042753282a1a251425182317321954052103210
private theorem box27768_11_gram40_checked : box27768_11_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram40_run (by decide +kernel)

def box27768_11_gram38 : Tree 12 := .split 7 0x9053954090539540905340515310 1 2 (81910155649775) box27768_11_gram39 box27768_11_gram40
private theorem box27768_11_gram38_checked : box27768_11_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram38_run box27768_11_gram38_left_eq box27768_11_gram38_right_eq box27768_11_gram39_checked box27768_11_gram40_checked

def box27768_11_gram36 : Tree 12 := .split 4 0x4251732152103210 0 5 (107760287403550) box27768_11_gram37 box27768_11_gram38
private theorem box27768_11_gram36_checked : box27768_11_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram36_run box27768_11_gram36_left_eq box27768_11_gram36_right_eq box27768_11_gram37_checked box27768_11_gram38_checked

def box27768_11_gram28 : Tree 12 := .split 13 0x9053637273217354753273a1a3214350a271a251405153105210 1 2 (73850986329107) box27768_11_gram29 box27768_11_gram36
private theorem box27768_11_gram28_checked : box27768_11_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram28_run box27768_11_gram28_left_eq box27768_11_gram28_right_eq box27768_11_gram29_checked box27768_11_gram36_checked

def box27768_11_gram18 : Tree 12 := .split 1 0x3210 0 5 (96597973334866) box27768_11_gram19 box27768_11_gram28
theorem box27768_11_gram18_checked : box27768_11_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram18_run box27768_11_gram18_left_eq box27768_11_gram18_right_eq box27768_11_gram19_checked box27768_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
