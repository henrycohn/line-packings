module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23658_7_start : Option (Grid 12) := box23658_7_startRows.map Grid.ofRows
private theorem box23658_7_start_eq : (some (angleStart row23658Pattern row23658Cuts (207851678114774, 208221114021707))) = box23658_7_start := by decide +kernel

private def box23658_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_start.bind (run row23658Orientation.signs 17 0x21602130631032107385605250315371502121303210738553717351216021303210))).map Grid.toRows)
private def box23658_7_gram0_run0 : Option (Grid 12) := box23658_7_gram0_run0Rows.map Grid.ofRows
private theorem box23658_7_gram0_run0_eq : (box23658_7_start.bind (run row23658Orientation.signs 17 0x21602130631032107385605250315371502121303210738553717351216021303210)) = box23658_7_gram0_run0 := by decide +kernel

private theorem box23658_7_gram0_run : box23658_7_start.bind (run row23658Orientation.signs 17 0x21602130631032107385605250315371502121303210738553717351216021303210) = box23658_7_gram0_run0 :=
  box23658_7_gram0_run0_eq

private def box23658_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram0_run0 0 0 1 11 (131291911040222) false).map Grid.toRows)
private def box23658_7_gram0_left : Option (Grid 12) := box23658_7_gram0_leftRows.map Grid.ofRows
private theorem box23658_7_gram0_left_eq : splitChild? row23658Orientation.signs box23658_7_gram0_run0 0 0 1 11 (131291911040222) false = box23658_7_gram0_left := by decide +kernel

private def box23658_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram0_run0 0 0 1 11 (131291911040222) true).map Grid.toRows)
private def box23658_7_gram0_right : Option (Grid 12) := box23658_7_gram0_rightRows.map Grid.ofRows
private theorem box23658_7_gram0_right_eq : splitChild? row23658Orientation.signs box23658_7_gram0_run0 0 0 1 11 (131291911040222) true = box23658_7_gram0_right := by decide +kernel

private def box23658_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram0_left.bind (run row23658Orientation.signs 31 0xa1766175a174a69376537153a37276526352537173513251753121303210a28753968253715321536352735121303210539663522130321021b521303210))).map Grid.toRows)
private def box23658_7_gram1_run0 : Option (Grid 12) := box23658_7_gram1_run0Rows.map Grid.ofRows
private theorem box23658_7_gram1_run0_eq : (box23658_7_gram0_left.bind (run row23658Orientation.signs 31 0xa1766175a174a69376537153a37276526352537173513251753121303210a28753968253715321536352735121303210539663522130321021b521303210)) = box23658_7_gram1_run0 := by decide +kernel

private theorem box23658_7_gram1_run : box23658_7_gram0_left.bind (run row23658Orientation.signs 31 0xa1766175a174a69376537153a37276526352537173513251753121303210a28753968253715321536352735121303210539663522130321021b521303210) = box23658_7_gram1_run0 :=
  box23658_7_gram1_run0_eq

def box23658_7_gram1 : Tree 12 := .close 31 0xa1766175a174a69376537153a37276526352537173513251753121303210a28753968253715321536352735121303210539663522130321021b521303210
private theorem box23658_7_gram1_checked : box23658_7_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_7_gram1_run (by decide +kernel)

private def box23658_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram0_right.bind (run row23658Orientation.signs 17 0x5371216021303210738560525371503171b47385b18585715371b781763121303210))).map Grid.toRows)
private def box23658_7_gram2_run0 : Option (Grid 12) := box23658_7_gram2_run0Rows.map Grid.ofRows
private theorem box23658_7_gram2_run0_eq : (box23658_7_gram0_right.bind (run row23658Orientation.signs 17 0x5371216021303210738560525371503171b47385b18585715371b781763121303210)) = box23658_7_gram2_run0 := by decide +kernel

private theorem box23658_7_gram2_run : box23658_7_gram0_right.bind (run row23658Orientation.signs 17 0x5371216021303210738560525371503171b47385b18585715371b781763121303210) = box23658_7_gram2_run0 :=
  box23658_7_gram2_run0_eq

private def box23658_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram2_run0 0 0 3 11 (-64011165240786) false).map Grid.toRows)
private def box23658_7_gram2_left : Option (Grid 12) := box23658_7_gram2_leftRows.map Grid.ofRows
private theorem box23658_7_gram2_left_eq : splitChild? row23658Orientation.signs box23658_7_gram2_run0 0 0 3 11 (-64011165240786) false = box23658_7_gram2_left := by decide +kernel

private def box23658_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram2_run0 0 0 3 11 (-64011165240786) true).map Grid.toRows)
private def box23658_7_gram2_right : Option (Grid 12) := box23658_7_gram2_rightRows.map Grid.ofRows
private theorem box23658_7_gram2_right_eq : splitChild? row23658Orientation.signs box23658_7_gram2_run0 0 0 3 11 (-64011165240786) true = box23658_7_gram2_right := by decide +kernel

private def box23658_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram2_left.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153a07263526052867153717061b351735150317621213063103210a287539661b5738571b48253b1535371631061b571b4b753b6536052b132b351503121303210))).map Grid.toRows)
private def box23658_7_gram3_run0 : Option (Grid 12) := box23658_7_gram3_run0Rows.map Grid.ofRows
private theorem box23658_7_gram3_run0_eq : (box23658_7_gram2_left.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153a07263526052867153717061b351735150317621213063103210a287539661b5738571b48253b1535371631061b571b4b753b6536052b132b351503121303210)) = box23658_7_gram3_run0 := by decide +kernel

private def box23658_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram3_run0.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153))).map Grid.toRows)
private def box23658_7_gram3_run32 : Option (Grid 12) := box23658_7_gram3_run32Rows.map Grid.ofRows
private theorem box23658_7_gram3_run32_eq : (box23658_7_gram3_run0.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153)) = box23658_7_gram3_run32 := by decide +kernel

private def box23658_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram3_run32.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653))).map Grid.toRows)
private def box23658_7_gram3_run64 : Option (Grid 12) := box23658_7_gram3_run64Rows.map Grid.ofRows
private theorem box23658_7_gram3_run64_eq : (box23658_7_gram3_run32.bind (run row23658Orientation.signs 32 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653)) = box23658_7_gram3_run64 := by decide +kernel

private def box23658_7_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram3_run64.bind (run row23658Orientation.signs 1 0xa175))).map Grid.toRows)
private def box23658_7_gram3_run96 : Option (Grid 12) := box23658_7_gram3_run96Rows.map Grid.ofRows
private theorem box23658_7_gram3_run96_eq : (box23658_7_gram3_run64.bind (run row23658Orientation.signs 1 0xa175)) = box23658_7_gram3_run96 := by decide +kernel

private theorem box23658_7_gram3_run : box23658_7_gram2_left.bind (run row23658Orientation.signs 97 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153a07263526052867153717061b351735150317621213063103210a287539661b5738571b48253b1535371631061b571b4b753b6536052b132b351503121303210) = box23658_7_gram3_run96 :=
  run_from_eq row23658Orientation.signs 32 65 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153a07263526052867153717061b351735150317621213063103210a287539661b5738571b48253b1535371631061b571b4b753b6536052b132b351503121303210 box23658_7_gram3_run0_eq (run_from_eq row23658Orientation.signs 32 33 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153 box23658_7_gram3_run32_eq (run_from_eq row23658Orientation.signs 32 1 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653 box23658_7_gram3_run64_eq (box23658_7_gram3_run96_eq)))

def box23658_7_gram3 : Tree 12 := .close 97 0xa175a5b4a1b471b4a5b354b3ba93a593b783b953b753a3729562b35173514351a541753192b0b9a0b9603210a396539673859265a2b3a0b3a693b9839863b6538653b2532153a0b295626352605254b1a6715371b351b05192315031762191602160213063103210a3b8539661b573859265ba74a1749563b753b653b15391532153a07263526052867153717061b351735150317621213063103210a287539661b5738571b48253b1535371631061b571b4b753b6536052b132b351503121303210
private theorem box23658_7_gram3_checked : box23658_7_gram3.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box23658_7_gram3_run (by decide +kernel)

private def box23658_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram2_right.bind (run row23658Orientation.signs 31 0x5371216021303210738571b46052b73253715031213032107385b185857153712160738571b46052b73253715031213032107385b1858571537171b4b732))).map Grid.toRows)
private def box23658_7_gram4_run0 : Option (Grid 12) := box23658_7_gram4_run0Rows.map Grid.ofRows
private theorem box23658_7_gram4_run0_eq : (box23658_7_gram2_right.bind (run row23658Orientation.signs 31 0x5371216021303210738571b46052b73253715031213032107385b185857153712160738571b46052b73253715031213032107385b1858571537171b4b732)) = box23658_7_gram4_run0 := by decide +kernel

private theorem box23658_7_gram4_run : box23658_7_gram2_right.bind (run row23658Orientation.signs 31 0x5371216021303210738571b46052b73253715031213032107385b185857153712160738571b46052b73253715031213032107385b1858571537171b4b732) = box23658_7_gram4_run0 :=
  box23658_7_gram4_run0_eq

private def box23658_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram4_run0 0 0 1 11 (168278848794804) false).map Grid.toRows)
private def box23658_7_gram4_left : Option (Grid 12) := box23658_7_gram4_leftRows.map Grid.ofRows
private theorem box23658_7_gram4_left_eq : splitChild? row23658Orientation.signs box23658_7_gram4_run0 0 0 1 11 (168278848794804) false = box23658_7_gram4_left := by decide +kernel

private def box23658_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_7_gram4_run0 0 0 1 11 (168278848794804) true).map Grid.toRows)
private def box23658_7_gram4_right : Option (Grid 12) := box23658_7_gram4_rightRows.map Grid.ofRows
private theorem box23658_7_gram4_right_eq : splitChild? row23658Orientation.signs box23658_7_gram4_run0 0 0 1 11 (168278848794804) true = box23658_7_gram4_right := by decide +kernel

private def box23658_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram4_left.bind (run row23658Orientation.signs 32 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b6217621213063103210539661b5738570b4a174a2b3b9535371b751b0514051b6212160213063103210a3b861b5738571b4ba74605254b1b7515031b62121303210))).map Grid.toRows)
private def box23658_7_gram5_run0 : Option (Grid 12) := box23658_7_gram5_run0Rows.map Grid.ofRows
private theorem box23658_7_gram5_run0_eq : (box23658_7_gram4_left.bind (run row23658Orientation.signs 32 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b6217621213063103210539661b5738570b4a174a2b3b9535371b751b0514051b6212160213063103210a3b861b5738571b4ba74605254b1b7515031b62121303210)) = box23658_7_gram5_run0 := by decide +kernel

private def box23658_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram5_run0.bind (run row23658Orientation.signs 32 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b621))).map Grid.toRows)
private def box23658_7_gram5_run32 : Option (Grid 12) := box23658_7_gram5_run32Rows.map Grid.ofRows
private theorem box23658_7_gram5_run32_eq : (box23658_7_gram5_run0.bind (run row23658Orientation.signs 32 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b621)) = box23658_7_gram5_run32 := by decide +kernel

private def box23658_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram5_run32.bind (run row23658Orientation.signs 10 0x60536352605253715031321063a95396738595b3))).map Grid.toRows)
private def box23658_7_gram5_run64 : Option (Grid 12) := box23658_7_gram5_run64Rows.map Grid.ofRows
private theorem box23658_7_gram5_run64_eq : (box23658_7_gram5_run32.bind (run row23658Orientation.signs 10 0x60536352605253715031321063a95396738595b3)) = box23658_7_gram5_run64 := by decide +kernel

private theorem box23658_7_gram5_run : box23658_7_gram4_left.bind (run row23658Orientation.signs 74 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b6217621213063103210539661b5738570b4a174a2b3b9535371b751b0514051b6212160213063103210a3b861b5738571b4ba74605254b1b7515031b62121303210) = box23658_7_gram5_run64 :=
  run_from_eq row23658Orientation.signs 32 42 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b6217621213063103210539661b5738570b4a174a2b3b9535371b751b0514051b6212160213063103210a3b861b5738571b4ba74605254b1b7515031b62121303210 box23658_7_gram5_run0_eq (run_from_eq row23658Orientation.signs 32 10 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b621 box23658_7_gram5_run32_eq (box23658_7_gram5_run64_eq))

def box23658_7_gram5 : Tree 12 := .close 74 0x60536352605253715031321063a95396738595b3b98398632153a3b2635286715371a6b0b9a02130631032105396a09661b5738571b4ba74a0b3b7838653b2532153a0726052a671537170617351b0515031b6217621213063103210539661b5738570b4a174a2b3b9535371b751b0514051b6212160213063103210a3b861b5738571b4ba74605254b1b7515031b62121303210
private theorem box23658_7_gram5_checked : box23658_7_gram5.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box23658_7_gram5_run (by decide +kernel)

private def box23658_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_7_gram4_right.bind (run row23658Orientation.signs 8 0xb072b781b231321071b421b4b273b781))).map Grid.toRows)
private def box23658_7_gram6_run0 : Option (Grid 12) := box23658_7_gram6_run0Rows.map Grid.ofRows
private theorem box23658_7_gram6_run0_eq : (box23658_7_gram4_right.bind (run row23658Orientation.signs 8 0xb072b781b231321071b421b4b273b781)) = box23658_7_gram6_run0 := by decide +kernel

private theorem box23658_7_gram6_run : box23658_7_gram4_right.bind (run row23658Orientation.signs 8 0xb072b781b231321071b421b4b273b781) = box23658_7_gram6_run0 :=
  box23658_7_gram6_run0_eq

def box23658_7_gram6 : Tree 12 := .close 8 0xb072b781b231321071b421b4b273b781
private theorem box23658_7_gram6_checked : box23658_7_gram6.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box23658_7_gram6_run (by decide +kernel)

def box23658_7_gram4 : Tree 12 := .split 31 0x5371216021303210738571b46052b73253715031213032107385b185857153712160738571b46052b73253715031213032107385b1858571537171b4b732 1 11 (168278848794804) box23658_7_gram5 box23658_7_gram6
private theorem box23658_7_gram4_checked : box23658_7_gram4.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23658_7_gram4_run box23658_7_gram4_left_eq box23658_7_gram4_right_eq box23658_7_gram5_checked box23658_7_gram6_checked

def box23658_7_gram2 : Tree 12 := .split 17 0x5371216021303210738560525371503171b47385b18585715371b781763121303210 3 11 (-64011165240786) box23658_7_gram3 box23658_7_gram4
private theorem box23658_7_gram2_checked : box23658_7_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23658_7_gram2_run box23658_7_gram2_left_eq box23658_7_gram2_right_eq box23658_7_gram3_checked box23658_7_gram4_checked

def box23658_7_gram0 : Tree 12 := .split 17 0x21602130631032107385605250315371502121303210738553717351216021303210 1 11 (131291911040222) box23658_7_gram1 box23658_7_gram2
private theorem box23658_7_gram0_checked : box23658_7_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_7_start = true :=
  Tree.checkToFrom_split_eq box23658_7_gram0_run box23658_7_gram0_left_eq box23658_7_gram0_right_eq box23658_7_gram1_checked box23658_7_gram2_checked

def box23658_7 : CoherenceTree 12 := .box box23658_7_gram0

theorem box23658_7_checked : box23658_7.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23658_7_gram0)
    box23658_7_start_eq box23658_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
