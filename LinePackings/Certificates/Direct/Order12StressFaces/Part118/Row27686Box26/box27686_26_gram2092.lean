module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2091_left.bind (run row27686Orientation.signs 12 0x61a5a653765363525273537121303210217375a154a1a371))).map Grid.toRows)
private def box27686_26_gram2092_run0 : Option (Grid 12) := box27686_26_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2092_run0_eq : (box27686_26_gram2091_left.bind (run row27686Orientation.signs 12 0x61a5a653765363525273537121303210217375a154a1a371)) = box27686_26_gram2092_run0 := by decide +kernel

private theorem box27686_26_gram2092_run : box27686_26_gram2091_left.bind (run row27686Orientation.signs 12 0x61a5a653765363525273537121303210217375a154a1a371) = box27686_26_gram2092_run0 :=
  box27686_26_gram2092_run0_eq

private def box27686_26_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2092_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2092_left : Option (Grid 12) := box27686_26_gram2092_leftRows.map Grid.ofRows
private theorem box27686_26_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2092_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2092_left := by decide +kernel

private def box27686_26_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2092_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2092_right : Option (Grid 12) := box27686_26_gram2092_rightRows.map Grid.ofRows
private theorem box27686_26_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2092_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2092_right := by decide +kernel

private def box27686_26_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2092_left.bind (run row27686Orientation.signs 32 0x61752173762132106175217376213210617521737621321021733210217387a132108173217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371))).map Grid.toRows)
private def box27686_26_gram2093_run0 : Option (Grid 12) := box27686_26_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2093_run0_eq : (box27686_26_gram2092_left.bind (run row27686Orientation.signs 32 0x61752173762132106175217376213210617521737621321021733210217387a132108173217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371)) = box27686_26_gram2093_run0 := by decide +kernel

private def box27686_26_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2093_run0.bind (run row27686Orientation.signs 4 0x6175217376213210))).map Grid.toRows)
private def box27686_26_gram2093_run32 : Option (Grid 12) := box27686_26_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2093_run32_eq : (box27686_26_gram2093_run0.bind (run row27686Orientation.signs 4 0x6175217376213210)) = box27686_26_gram2093_run32 := by decide +kernel

private theorem box27686_26_gram2093_run : box27686_26_gram2092_left.bind (run row27686Orientation.signs 36 0x61752173762132106175217376213210617521737621321021733210217387a132108173217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371) = box27686_26_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61752173762132106175217376213210617521737621321021733210217387a132108173217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371 box27686_26_gram2093_run0_eq (box27686_26_gram2093_run32_eq)

private def box27686_26_gram2093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2093_run32 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram2093_left : Option (Grid 12) := box27686_26_gram2093_leftRows.map Grid.ofRows
private theorem box27686_26_gram2093_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2093_run32 0 0 3 7 (49586486333752) false = box27686_26_gram2093_left := by decide +kernel

private def box27686_26_gram2093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2093_run32 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram2093_right : Option (Grid 12) := box27686_26_gram2093_rightRows.map Grid.ofRows
private theorem box27686_26_gram2093_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2093_run32 0 0 3 7 (49586486333752) true = box27686_26_gram2093_right := by decide +kernel

private def box27686_26_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2093_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b661a58273217387a196719731a6218621762198409140321084a76175a27382738173217380739143904387a140317621321087a381732173a37143717031))).map Grid.toRows)
private def box27686_26_gram2094_run0 : Option (Grid 12) := box27686_26_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2094_run0_eq : (box27686_26_gram2093_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b661a58273217387a196719731a6218621762198409140321084a76175a27382738173217380739143904387a140317621321087a381732173a37143717031)) = box27686_26_gram2094_run0 := by decide +kernel

private def box27686_26_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2094_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967186217621984086b996b884a7))).map Grid.toRows)
private def box27686_26_gram2094_run32 : Option (Grid 12) := box27686_26_gram2094_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2094_run32_eq : (box27686_26_gram2094_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967186217621984086b996b884a7)) = box27686_26_gram2094_run32 := by decide +kernel

private theorem box27686_26_gram2094_run : box27686_26_gram2093_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967186217621984086b996b884a798b661a58273217387a196719731a6218621762198409140321084a76175a27382738173217380739143904387a140317621321087a381732173a37143717031) = box27686_26_gram2094_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967186217621984086b996b884a798b661a58273217387a196719731a6218621762198409140321084a76175a27382738173217380739143904387a140317621321087a381732173a37143717031 box27686_26_gram2094_run0_eq (box27686_26_gram2094_run32_eq)

def box27686_26_gram2094 : Tree 12 := .close 42 0x86b996b898b6967186217621984086b996b884a798b661a58273217387a196719731a6218621762198409140321084a76175a27382738173217380739143904387a140317621321087a381732173a37143717031
private theorem box27686_26_gram2094_checked : box27686_26_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2093_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2094_run (by decide +kernel)

private def box27686_26_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2093_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a273a3826182826186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210))).map Grid.toRows)
private def box27686_26_gram2095_run0 : Option (Grid 12) := box27686_26_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2095_run0_eq : (box27686_26_gram2093_right.bind (run row27686Orientation.signs 32 0x2186617575a382a3a273a3826182826186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210)) = box27686_26_gram2095_run0 := by decide +kernel

private def box27686_26_gram2095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2095_run0.bind (run row27686Orientation.signs 12 0x2186617575a382a3a273a3826182826186b996b898b66175))).map Grid.toRows)
private def box27686_26_gram2095_run32 : Option (Grid 12) := box27686_26_gram2095_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2095_run32_eq : (box27686_26_gram2095_run0.bind (run row27686Orientation.signs 12 0x2186617575a382a3a273a3826182826186b996b898b66175)) = box27686_26_gram2095_run32 := by decide +kernel

private theorem box27686_26_gram2095_run : box27686_26_gram2093_right.bind (run row27686Orientation.signs 44 0x2186617575a382a3a273a3826182826186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210) = box27686_26_gram2095_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x2186617575a382a3a273a3826182826186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210 box27686_26_gram2095_run0_eq (box27686_26_gram2095_run32_eq)

def box27686_26_gram2095 : Tree 12 := .close 44 0x2186617575a382a3a273a3826182826186b996b898b66175a2738273217396719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210
private theorem box27686_26_gram2095_checked : box27686_26_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2093_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2095_run (by decide +kernel)

def box27686_26_gram2093 : Tree 12 := .split 36 0x61752173762132106175217376213210617521737621321021733210217387a132108173217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371 3 7 (49586486333752) box27686_26_gram2094 box27686_26_gram2095
private theorem box27686_26_gram2093_checked : box27686_26_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2092_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2093_run box27686_26_gram2093_left_eq box27686_26_gram2093_right_eq box27686_26_gram2094_checked box27686_26_gram2095_checked

private def box27686_26_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2092_right.bind (run row27686Orientation.signs 6 0x5031537175a1a47154714371))).map Grid.toRows)
private def box27686_26_gram2096_run0 : Option (Grid 12) := box27686_26_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2096_run0_eq : (box27686_26_gram2092_right.bind (run row27686Orientation.signs 6 0x5031537175a1a47154714371)) = box27686_26_gram2096_run0 := by decide +kernel

private theorem box27686_26_gram2096_run : box27686_26_gram2092_right.bind (run row27686Orientation.signs 6 0x5031537175a1a47154714371) = box27686_26_gram2096_run0 :=
  box27686_26_gram2096_run0_eq

private def box27686_26_gram2096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2096_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram2096_left : Option (Grid 12) := box27686_26_gram2096_leftRows.map Grid.ofRows
private theorem box27686_26_gram2096_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2096_run0 0 0 3 7 (49586486333752) false = box27686_26_gram2096_left := by decide +kernel

private def box27686_26_gram2096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2096_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram2096_right : Option (Grid 12) := box27686_26_gram2096_rightRows.map Grid.ofRows
private theorem box27686_26_gram2096_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2096_run0 0 0 3 7 (49586486333752) true = box27686_26_gram2096_right := by decide +kernel

private def box27686_26_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2096_left.bind (run row27686Orientation.signs 32 0x605264717621321084a764a552738173217387a1a6212130321061757621213032106175a27382738173217387a15031403176212130321043a787a321735073a37153717031))).map Grid.toRows)
private def box27686_26_gram2097_run0 : Option (Grid 12) := box27686_26_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2097_run0_eq : (box27686_26_gram2096_left.bind (run row27686Orientation.signs 32 0x605264717621321084a764a552738173217387a1a6212130321061757621213032106175a27382738173217387a15031403176212130321043a787a321735073a37153717031)) = box27686_26_gram2097_run0 := by decide +kernel

private def box27686_26_gram2097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2097_run0.bind (run row27686Orientation.signs 3 0x605264717621))).map Grid.toRows)
private def box27686_26_gram2097_run32 : Option (Grid 12) := box27686_26_gram2097_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2097_run32_eq : (box27686_26_gram2097_run0.bind (run row27686Orientation.signs 3 0x605264717621)) = box27686_26_gram2097_run32 := by decide +kernel

private theorem box27686_26_gram2097_run : box27686_26_gram2096_left.bind (run row27686Orientation.signs 35 0x605264717621321084a764a552738173217387a1a6212130321061757621213032106175a27382738173217387a15031403176212130321043a787a321735073a37153717031) = box27686_26_gram2097_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x605264717621321084a764a552738173217387a1a6212130321061757621213032106175a27382738173217387a15031403176212130321043a787a321735073a37153717031 box27686_26_gram2097_run0_eq (box27686_26_gram2097_run32_eq)

private def box27686_26_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2097_run32 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2097_left : Option (Grid 12) := box27686_26_gram2097_leftRows.map Grid.ofRows
private theorem box27686_26_gram2097_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2097_run32 0 0 1 10 (123887935485335) false = box27686_26_gram2097_left := by decide +kernel

private def box27686_26_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2097_run32 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2097_right : Option (Grid 12) := box27686_26_gram2097_rightRows.map Grid.ofRows
private theorem box27686_26_gram2097_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2097_run32 0 0 1 10 (123887935485335) true = box27686_26_gram2097_right := by decide +kernel

private def box27686_26_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2097_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b681738621984096406475617587a382a3a2738173807387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2098_run0 : Option (Grid 12) := box27686_26_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2098_run0_eq : (box27686_26_gram2097_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b681738621984096406475617587a382a3a2738173807387a175a184a154a182a1a471a371)) = box27686_26_gram2098_run0 := by decide +kernel

private theorem box27686_26_gram2098_run : box27686_26_gram2097_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b681738621984096406475617587a382a3a2738173807387a175a184a154a182a1a471a371) = box27686_26_gram2098_run0 :=
  box27686_26_gram2098_run0_eq

def box27686_26_gram2098 : Tree 12 := .close 23 0x8162826186b996b898b681738621984096406475617587a382a3a2738173807387a175a184a154a182a1a471a371
private theorem box27686_26_gram2098_checked : box27686_26_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2097_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2098_run (by decide +kernel)

private def box27686_26_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2097_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6964086b996b898b6862160219840964084a764756375617587a382a3a2738173807387a175a154a182a1a371))).map Grid.toRows)
private def box27686_26_gram2099_run0 : Option (Grid 12) := box27686_26_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2099_run0_eq : (box27686_26_gram2097_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6964086b996b898b6862160219840964084a764756375617587a382a3a2738173807387a175a154a182a1a371)) = box27686_26_gram2099_run0 := by decide +kernel

private theorem box27686_26_gram2099_run : box27686_26_gram2097_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6964086b996b898b6862160219840964084a764756375617587a382a3a2738173807387a175a154a182a1a371) = box27686_26_gram2099_run0 :=
  box27686_26_gram2099_run0_eq

def box27686_26_gram2099 : Tree 12 := .close 26 0x63b996b8b39898b6964086b996b898b6862160219840964084a764756375617587a382a3a2738173807387a175a154a182a1a371
private theorem box27686_26_gram2099_checked : box27686_26_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2097_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2099_run (by decide +kernel)

def box27686_26_gram2097 : Tree 12 := .split 35 0x605264717621321084a764a552738173217387a1a6212130321061757621213032106175a27382738173217387a15031403176212130321043a787a321735073a37153717031 1 10 (123887935485335) box27686_26_gram2098 box27686_26_gram2099
private theorem box27686_26_gram2097_checked : box27686_26_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2096_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2097_run box27686_26_gram2097_left_eq box27686_26_gram2097_right_eq box27686_26_gram2098_checked box27686_26_gram2099_checked

private def box27686_26_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2096_right.bind (run row27686Orientation.signs 32 0x64a552732173a62132106175a2732173762132106175217332102173762132108173217387a1321084a78173217387a132108173217387a132108273817321734031321043a787a321735073a37143717031))).map Grid.toRows)
private def box27686_26_gram2100_run0 : Option (Grid 12) := box27686_26_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2100_run0_eq : (box27686_26_gram2096_right.bind (run row27686Orientation.signs 32 0x64a552732173a62132106175a2732173762132106175217332102173762132108173217387a1321084a78173217387a132108173217387a132108273817321734031321043a787a321735073a37143717031)) = box27686_26_gram2100_run0 := by decide +kernel

private def box27686_26_gram2100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2100_run0.bind (run row27686Orientation.signs 9 0x64a552732173a62132106175a27321737621))).map Grid.toRows)
private def box27686_26_gram2100_run32 : Option (Grid 12) := box27686_26_gram2100_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2100_run32_eq : (box27686_26_gram2100_run0.bind (run row27686Orientation.signs 9 0x64a552732173a62132106175a27321737621)) = box27686_26_gram2100_run32 := by decide +kernel

private theorem box27686_26_gram2100_run : box27686_26_gram2096_right.bind (run row27686Orientation.signs 41 0x64a552732173a62132106175a2732173762132106175217332102173762132108173217387a1321084a78173217387a132108173217387a132108273817321734031321043a787a321735073a37143717031) = box27686_26_gram2100_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x64a552732173a62132106175a2732173762132106175217332102173762132108173217387a1321084a78173217387a132108173217387a132108273817321734031321043a787a321735073a37143717031 box27686_26_gram2100_run0_eq (box27686_26_gram2100_run32_eq)

private def box27686_26_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2100_run32 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2100_left : Option (Grid 12) := box27686_26_gram2100_leftRows.map Grid.ofRows
private theorem box27686_26_gram2100_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2100_run32 0 0 1 10 (123887935485335) false = box27686_26_gram2100_left := by decide +kernel

private def box27686_26_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2100_run32 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2100_right : Option (Grid 12) := box27686_26_gram2100_rightRows.map Grid.ofRows
private theorem box27686_26_gram2100_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2100_run32 0 0 1 10 (123887935485335) true = box27686_26_gram2100_right := by decide +kernel

private def box27686_26_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2100_left.bind (run row27686Orientation.signs 29 0x6182826186b996b898b68273817387a18621984096406475617587a382a3a273817321738073605287a175a184a154a182a16471a37176213210))).map Grid.toRows)
private def box27686_26_gram2101_run0 : Option (Grid 12) := box27686_26_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2101_run0_eq : (box27686_26_gram2100_left.bind (run row27686Orientation.signs 29 0x6182826186b996b898b68273817387a18621984096406475617587a382a3a273817321738073605287a175a184a154a182a16471a37176213210)) = box27686_26_gram2101_run0 := by decide +kernel

private theorem box27686_26_gram2101_run : box27686_26_gram2100_left.bind (run row27686Orientation.signs 29 0x6182826186b996b898b68273817387a18621984096406475617587a382a3a273817321738073605287a175a184a154a182a16471a37176213210) = box27686_26_gram2101_run0 :=
  box27686_26_gram2101_run0_eq

def box27686_26_gram2101 : Tree 12 := .close 29 0x6182826186b996b898b68273817387a18621984096406475617587a382a3a273817321738073605287a175a184a154a182a16471a37176213210
private theorem box27686_26_gram2101_checked : box27686_26_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2100_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2101_run (by decide +kernel)

private def box27686_26_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2100_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6816371a9409840964086b996b898b6817380736052a62186219840964064756175a97487a382a3a27352738173a0738073605287a175a184a154a182a1a4716471a371))).map Grid.toRows)
private def box27686_26_gram2102_run0 : Option (Grid 12) := box27686_26_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2102_run0_eq : (box27686_26_gram2100_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6816371a9409840964086b996b898b6817380736052a62186219840964064756175a97487a382a3a27352738173a0738073605287a175a184a154a182a1a4716471a371)) = box27686_26_gram2102_run0 := by decide +kernel

private def box27686_26_gram2102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2102_run0.bind (run row27686Orientation.signs 5 0x63a996b898b6a6816371))).map Grid.toRows)
private def box27686_26_gram2102_run32 : Option (Grid 12) := box27686_26_gram2102_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2102_run32_eq : (box27686_26_gram2102_run0.bind (run row27686Orientation.signs 5 0x63a996b898b6a6816371)) = box27686_26_gram2102_run32 := by decide +kernel

private theorem box27686_26_gram2102_run : box27686_26_gram2100_right.bind (run row27686Orientation.signs 37 0x63a996b898b6a6816371a9409840964086b996b898b6817380736052a62186219840964064756175a97487a382a3a27352738173a0738073605287a175a184a154a182a1a4716471a371) = box27686_26_gram2102_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63a996b898b6a6816371a9409840964086b996b898b6817380736052a62186219840964064756175a97487a382a3a27352738173a0738073605287a175a184a154a182a1a4716471a371 box27686_26_gram2102_run0_eq (box27686_26_gram2102_run32_eq)

def box27686_26_gram2102 : Tree 12 := .close 37 0x63a996b898b6a6816371a9409840964086b996b898b6817380736052a62186219840964064756175a97487a382a3a27352738173a0738073605287a175a184a154a182a1a4716471a371
private theorem box27686_26_gram2102_checked : box27686_26_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2100_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2102_run (by decide +kernel)

def box27686_26_gram2100 : Tree 12 := .split 41 0x64a552732173a62132106175a2732173762132106175217332102173762132108173217387a1321084a78173217387a132108173217387a132108273817321734031321043a787a321735073a37143717031 1 10 (123887935485335) box27686_26_gram2101 box27686_26_gram2102
private theorem box27686_26_gram2100_checked : box27686_26_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2096_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2100_run box27686_26_gram2100_left_eq box27686_26_gram2100_right_eq box27686_26_gram2101_checked box27686_26_gram2102_checked

def box27686_26_gram2096 : Tree 12 := .split 6 0x5031537175a1a47154714371 3 7 (49586486333752) box27686_26_gram2097 box27686_26_gram2100
private theorem box27686_26_gram2096_checked : box27686_26_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2092_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2096_run box27686_26_gram2096_left_eq box27686_26_gram2096_right_eq box27686_26_gram2097_checked box27686_26_gram2100_checked

def box27686_26_gram2092 : Tree 12 := .split 12 0x61a5a653765363525273537121303210217375a154a1a371 1 7 (-38946335238856) box27686_26_gram2093 box27686_26_gram2096
theorem box27686_26_gram2092_checked : box27686_26_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2091_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2092_run box27686_26_gram2092_left_eq box27686_26_gram2092_right_eq box27686_26_gram2093_checked box27686_26_gram2096_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
