module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1064_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_17_gram1065_run0 : Option (Grid 12) := box27686_17_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1065_run0_eq : (box27686_17_gram1064_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_17_gram1065_run0 := by decide +kernel

private theorem box27686_17_gram1065_run : box27686_17_gram1064_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_17_gram1065_run0 :=
  box27686_17_gram1065_run0_eq

private def box27686_17_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1065_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1065_left : Option (Grid 12) := box27686_17_gram1065_leftRows.map Grid.ofRows
private theorem box27686_17_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1065_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1065_left := by decide +kernel

private def box27686_17_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1065_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1065_right : Option (Grid 12) := box27686_17_gram1065_rightRows.map Grid.ofRows
private theorem box27686_17_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1065_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1065_right := by decide +kernel

private def box27686_17_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1065_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_17_gram1066_run0 : Option (Grid 12) := box27686_17_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1066_run0_eq : (box27686_17_gram1065_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_17_gram1066_run0 := by decide +kernel

private theorem box27686_17_gram1066_run : box27686_17_gram1065_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_17_gram1066_run0 :=
  box27686_17_gram1066_run0_eq

private def box27686_17_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1066_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1066_left : Option (Grid 12) := box27686_17_gram1066_leftRows.map Grid.ofRows
private theorem box27686_17_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1066_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1066_left := by decide +kernel

private def box27686_17_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1066_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1066_right : Option (Grid 12) := box27686_17_gram1066_rightRows.map Grid.ofRows
private theorem box27686_17_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1066_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1066_right := by decide +kernel

private def box27686_17_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1066_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793b193819397839873907387a1b39884a78793849381939783987397409140981087a35273217380735371a3414031327087a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_17_gram1067_run0 : Option (Grid 12) := box27686_17_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1067_run0_eq : (box27686_17_gram1066_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793b193819397839873907387a1b39884a78793849381939783987397409140981087a35273217380735371a3414031327087a3914375a1a471a371437197317031)) = box27686_17_gram1067_run0 := by decide +kernel

private def box27686_17_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1067_run0.bind (run row27686Orientation.signs 29 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793))).map Grid.toRows)
private def box27686_17_gram1067_run32 : Option (Grid 12) := box27686_17_gram1067_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1067_run32_eq : (box27686_17_gram1067_run0.bind (run row27686Orientation.signs 29 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793)) = box27686_17_gram1067_run32 := by decide +kernel

private theorem box27686_17_gram1067_run : box27686_17_gram1066_left.bind (run row27686Orientation.signs 61 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793b193819397839873907387a1b39884a78793849381939783987397409140981087a35273217380735371a3414031327087a3914375a1a471a371437197317031) = box27686_17_gram1067_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793b193819397839873907387a1b39884a78793849381939783987397409140981087a35273217380735371a3414031327087a3914375a1a471a371437197317031 box27686_17_gram1067_run0_eq (box27686_17_gram1067_run32_eq)

def box27686_17_gram1067 : Tree 12 := .close 61 0xb265b273b753b562b732b781b2818741b398b19852b6b265b184b2a381939873b573a2738273917387a1ba81b78187419740b398b1989174b793b193819397839873907387a1b39884a78793849381939783987397409140981087a35273217380735371a3414031327087a3914375a1a471a371437197317031
private theorem box27686_17_gram1067_checked : box27686_17_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1066_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1067_run (by decide +kernel)

private def box27686_17_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1066_right.bind (run row27686Orientation.signs 28 0x81939840807384718741849381939873984084a787938493807398719740914087a321736372a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1068_run0 : Option (Grid 12) := box27686_17_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1068_run0_eq : (box27686_17_gram1066_right.bind (run row27686Orientation.signs 28 0x81939840807384718741849381939873984084a787938493807398719740914087a321736372a3419731403132709143a471a37143717031)) = box27686_17_gram1068_run0 := by decide +kernel

private theorem box27686_17_gram1068_run : box27686_17_gram1066_right.bind (run row27686Orientation.signs 28 0x81939840807384718741849381939873984084a787938493807398719740914087a321736372a3419731403132709143a471a37143717031) = box27686_17_gram1068_run0 :=
  box27686_17_gram1068_run0_eq

private def box27686_17_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1068_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1068_left : Option (Grid 12) := box27686_17_gram1068_leftRows.map Grid.ofRows
private theorem box27686_17_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1068_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1068_left := by decide +kernel

private def box27686_17_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1068_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1068_right : Option (Grid 12) := box27686_17_gram1068_rightRows.map Grid.ofRows
private theorem box27686_17_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1068_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1068_right := by decide +kernel

private def box27686_17_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1068_left.bind (run row27686Orientation.signs 32 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184917498a3b793b1938193b783978352739173807387a1809153718741a3419031a490a9409840b39891748193a98397839873a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_17_gram1069_run0 : Option (Grid 12) := box27686_17_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1069_run0_eq : (box27686_17_gram1068_left.bind (run row27686Orientation.signs 32 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184917498a3b793b1938193b783978352739173807387a1809153718741a3419031a490a9409840b39891748193a98397839873a073807387a175a184a1a471a371)) = box27686_17_gram1069_run0 := by decide +kernel

private def box27686_17_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1069_run0.bind (run row27686Orientation.signs 26 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184))).map Grid.toRows)
private def box27686_17_gram1069_run32 : Option (Grid 12) := box27686_17_gram1069_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1069_run32_eq : (box27686_17_gram1069_run0.bind (run row27686Orientation.signs 26 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184)) = box27686_17_gram1069_run32 := by decide +kernel

private theorem box27686_17_gram1069_run : box27686_17_gram1068_left.bind (run row27686Orientation.signs 58 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184917498a3b793b1938193b783978352739173807387a1809153718741a3419031a490a9409840b39891748193a98397839873a073807387a175a184a1a471a371) = box27686_17_gram1069_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184917498a3b793b1938193b783978352739173807387a1809153718741a3419031a490a9409840b39891748193a98397839873a073807387a175a184a1a471a371 box27686_17_gram1069_run0_eq (box27686_17_gram1069_run32_eq)

def box27686_17_gram1069 : Tree 12 := .close 58 0x21b661a5b1757194b1849783b573b27391732173b753a653635287a1b781b57187418490819032709840b398b19884a77094b184917498a3b793b1938193b783978352739173807387a1809153718741a3419031a490a9409840b39891748193a98397839873a073807387a175a184a1a471a371
private theorem box27686_17_gram1069_checked : box27686_17_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1068_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1069_run (by decide +kernel)

private def box27686_17_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1068_right.bind (run row27686Orientation.signs 32 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b78397838273a65363528471a05187415031a9409140b39898a387a390a38193a9839873a2735273a073847154715371a341a940a67587a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1070_run0 : Option (Grid 12) := box27686_17_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1070_run0_eq : (box27686_17_gram1068_right.bind (run row27686Orientation.signs 32 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b78397838273a65363528471a05187415031a9409140b39898a387a390a38193a9839873a2735273a073847154715371a341a940a67587a3a07375a1a471a051a341)) = box27686_17_gram1070_run0 := by decide +kernel

private def box27686_17_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1070_run0.bind (run row27686Orientation.signs 32 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b783))).map Grid.toRows)
private def box27686_17_gram1070_run32 : Option (Grid 12) := box27686_17_gram1070_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1070_run32_eq : (box27686_17_gram1070_run0.bind (run row27686Orientation.signs 32 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b783)) = box27686_17_gram1070_run32 := by decide +kernel

private def box27686_17_gram1070_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1070_run32.bind (run row27686Orientation.signs 29 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a94097409140))).map Grid.toRows)
private def box27686_17_gram1070_run64 : Option (Grid 12) := box27686_17_gram1070_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1070_run64_eq : (box27686_17_gram1070_run32.bind (run row27686Orientation.signs 29 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a94097409140)) = box27686_17_gram1070_run64 := by decide +kernel

private theorem box27686_17_gram1070_run : box27686_17_gram1068_right.bind (run row27686Orientation.signs 93 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b78397838273a65363528471a05187415031a9409140b39898a387a390a38193a9839873a2735273a073847154715371a341a940a67587a3a07375a1a471a051a341) = box27686_17_gram1070_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b78397838273a65363528471a05187415031a9409140b39898a387a390a38193a9839873a2735273a073847154715371a341a940a67587a3a07375a1a471a051a341 box27686_17_gram1070_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b783 box27686_17_gram1070_run32_eq (box27686_17_gram1070_run64_eq))

def box27686_17_gram1070 : Tree 12 := .close 93 0xa965957497a3a693a983a3826352826186b996b852b6617598a396a3b2a38193b5738273b7927692956287a19671a621862192a0a9409740914063b996b8b39861a5b265917498a3b2a392a390a381939783b57382737692967287a18741a621862192a0a94097409140b39861a5b79498a392a390a38193b78397838273a65363528471a05187415031a9409140b39898a387a390a38193a9839873a2735273a073847154715371a341a940a67587a3a07375a1a471a051a341
private theorem box27686_17_gram1070_checked : box27686_17_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1068_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1070_run (by decide +kernel)

def box27686_17_gram1068 : Tree 12 := .split 28 0x81939840807384718741849381939873984084a787938493807398719740914087a321736372a3419731403132709143a471a37143717031 1 10 (126464569001375) box27686_17_gram1069 box27686_17_gram1070
private theorem box27686_17_gram1068_checked : box27686_17_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1066_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1068_run box27686_17_gram1068_left_eq box27686_17_gram1068_right_eq box27686_17_gram1069_checked box27686_17_gram1070_checked

def box27686_17_gram1066 : Tree 12 := .split 1 0x9230 1 7 (-80379861973071) box27686_17_gram1067 box27686_17_gram1068
private theorem box27686_17_gram1066_checked : box27686_17_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1065_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1066_run box27686_17_gram1066_left_eq box27686_17_gram1066_right_eq box27686_17_gram1067_checked box27686_17_gram1068_checked

private def box27686_17_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1065_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_17_gram1071_run0 : Option (Grid 12) := box27686_17_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1071_run0_eq : (box27686_17_gram1065_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_17_gram1071_run0 := by decide +kernel

private theorem box27686_17_gram1071_run : box27686_17_gram1065_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_17_gram1071_run0 :=
  box27686_17_gram1071_run0_eq

private def box27686_17_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1071_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1071_left : Option (Grid 12) := box27686_17_gram1071_leftRows.map Grid.ofRows
private theorem box27686_17_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1071_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1071_left := by decide +kernel

private def box27686_17_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1071_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1071_right : Option (Grid 12) := box27686_17_gram1071_rightRows.map Grid.ofRows
private theorem box27686_17_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1071_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1071_right := by decide +kernel

private def box27686_17_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1071_left.bind (run row27686Orientation.signs 32 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a0849174819397839173807387a18741a49084a7879384938193a9839783987398409740914084a787a384938073a3414031981087a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_17_gram1072_run0 : Option (Grid 12) := box27686_17_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1072_run0_eq : (box27686_17_gram1071_left.bind (run row27686Orientation.signs 32 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a0849174819397839173807387a18741a49084a7879384938193a9839783987398409740914084a787a384938073a3414031981087a380a3a0739143a471a371437197317031)) = box27686_17_gram1072_run0 := by decide +kernel

private def box27686_17_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1072_run0.bind (run row27686Orientation.signs 24 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a08491748193))).map Grid.toRows)
private def box27686_17_gram1072_run32 : Option (Grid 12) := box27686_17_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1072_run32_eq : (box27686_17_gram1072_run0.bind (run row27686Orientation.signs 24 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a08491748193)) = box27686_17_gram1072_run32 := by decide +kernel

private theorem box27686_17_gram1072_run : box27686_17_gram1071_left.bind (run row27686Orientation.signs 56 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a0849174819397839173807387a18741a49084a7879384938193a9839783987398409740914084a787a384938073a3414031981087a380a3a0739143a471a371437197317031) = box27686_17_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a0849174819397839173807387a18741a49084a7879384938193a9839783987398409740914084a787a384938073a3414031981087a380a3a0739143a471a371437197317031 box27686_17_gram1072_run0_eq (box27686_17_gram1072_run32_eq)

def box27686_17_gram1072 : Tree 12 := .close 56 0x81a7719481749783917387a187418490984084a7819397839173807387a1809187419031a490984084a7a0849174819397839173807387a18741a49084a7879384938193a9839783987398409740914084a787a384938073a3414031981087a380a3a0739143a471a371437197317031
private theorem box27686_17_gram1072_checked : box27686_17_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1071_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1072_run (by decide +kernel)

private def box27686_17_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1071_right.bind (run row27686Orientation.signs 32 0x819398408471807387a1819398408471807387a18741819398408073847184938193987387419840849384a0974091408430981087a32173a0738073a34197314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1073_run0 : Option (Grid 12) := box27686_17_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1073_run0_eq : (box27686_17_gram1071_right.bind (run row27686Orientation.signs 32 0x819398408471807387a1819398408471807387a18741819398408073847184938193987387419840849384a0974091408430981087a32173a0738073a34197314031327087a39143a471a37143717031)) = box27686_17_gram1073_run0 := by decide +kernel

private def box27686_17_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1073_run0.bind (run row27686Orientation.signs 8 0x819398408471807387a1819398408471))).map Grid.toRows)
private def box27686_17_gram1073_run32 : Option (Grid 12) := box27686_17_gram1073_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1073_run32_eq : (box27686_17_gram1073_run0.bind (run row27686Orientation.signs 8 0x819398408471807387a1819398408471)) = box27686_17_gram1073_run32 := by decide +kernel

private theorem box27686_17_gram1073_run : box27686_17_gram1071_right.bind (run row27686Orientation.signs 40 0x819398408471807387a1819398408471807387a18741819398408073847184938193987387419840849384a0974091408430981087a32173a0738073a34197314031327087a39143a471a37143717031) = box27686_17_gram1073_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x819398408471807387a1819398408471807387a18741819398408073847184938193987387419840849384a0974091408430981087a32173a0738073a34197314031327087a39143a471a37143717031 box27686_17_gram1073_run0_eq (box27686_17_gram1073_run32_eq)

private def box27686_17_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1073_run32 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1073_left : Option (Grid 12) := box27686_17_gram1073_leftRows.map Grid.ofRows
private theorem box27686_17_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1073_run32 0 0 1 10 (126464569001375) false = box27686_17_gram1073_left := by decide +kernel

private def box27686_17_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1073_run32 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1073_right : Option (Grid 12) := box27686_17_gram1073_rightRows.map Grid.ofRows
private theorem box27686_17_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1073_run32 0 0 1 10 (126464569001375) true = box27686_17_gram1073_right := by decide +kernel

private def box27686_17_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1073_left.bind (run row27686Orientation.signs 24 0x8093987387a190a180a1a981973191a081909810a084a9749174a9839783a073807387a184a1a481a471a371a0518741))).map Grid.toRows)
private def box27686_17_gram1074_run0 : Option (Grid 12) := box27686_17_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1074_run0_eq : (box27686_17_gram1073_left.bind (run row27686Orientation.signs 24 0x8093987387a190a180a1a981973191a081909810a084a9749174a9839783a073807387a184a1a481a471a371a0518741)) = box27686_17_gram1074_run0 := by decide +kernel

private theorem box27686_17_gram1074_run : box27686_17_gram1073_left.bind (run row27686Orientation.signs 24 0x8093987387a190a180a1a981973191a081909810a084a9749174a9839783a073807387a184a1a481a471a371a0518741) = box27686_17_gram1074_run0 :=
  box27686_17_gram1074_run0_eq

def box27686_17_gram1074 : Tree 12 := .close 24 0x8093987387a190a180a1a981973191a081909810a084a9749174a9839783a073807387a184a1a481a471a371a0518741
private theorem box27686_17_gram1074_checked : box27686_17_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1073_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1074_run (by decide +kernel)

private def box27686_17_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1073_right.bind (run row27686Orientation.signs 32 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a782a79174b7939783b1838273807387a1a051874190315031b39898a38193a983a273527391735371a341a940984091749783a07387a175a184a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1075_run0 : Option (Grid 12) := box27686_17_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1075_run0_eq : (box27686_17_gram1073_right.bind (run row27686Orientation.signs 32 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a782a79174b7939783b1838273807387a1a051874190315031b39898a38193a983a273527391735371a341a940984091749783a07387a175a184a1a471a051a341)) = box27686_17_gram1075_run0 := by decide +kernel

private def box27686_17_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1075_run0.bind (run row27686Orientation.signs 26 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a7))).map Grid.toRows)
private def box27686_17_gram1075_run32 : Option (Grid 12) := box27686_17_gram1075_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1075_run32_eq : (box27686_17_gram1075_run0.bind (run row27686Orientation.signs 26 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a7)) = box27686_17_gram1075_run32 := by decide +kernel

private theorem box27686_17_gram1075_run : box27686_17_gram1073_right.bind (run row27686Orientation.signs 58 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a782a79174b7939783b1838273807387a1a051874190315031b39898a38193a983a273527391735371a341a940984091749783a07387a175a184a1a471a051a341) = box27686_17_gram1075_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a782a79174b7939783b1838273807387a1a051874190315031b39898a38193a983a273527391735371a341a940984091749783a07387a175a184a1a471a051a341 box27686_17_gram1075_run0_eq (box27686_17_gram1075_run32_eq)

def box27686_17_gram1075 : Tree 12 := .close 58 0x21b8b2a8b175b265b184b5738273b792ba3287a1b7a8b2a8b398b26592a38193b5739173ba81b78192a0a94098409740b19884a782a79174b7939783b1838273807387a1a051874190315031b39898a38193a983a273527391735371a341a940984091749783a07387a175a184a1a471a051a341
private theorem box27686_17_gram1075_checked : box27686_17_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1073_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1075_run (by decide +kernel)

def box27686_17_gram1073 : Tree 12 := .split 40 0x819398408471807387a1819398408471807387a18741819398408073847184938193987387419840849384a0974091408430981087a32173a0738073a34197314031327087a39143a471a37143717031 1 10 (126464569001375) box27686_17_gram1074 box27686_17_gram1075
private theorem box27686_17_gram1073_checked : box27686_17_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1071_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1073_run box27686_17_gram1073_left_eq box27686_17_gram1073_right_eq box27686_17_gram1074_checked box27686_17_gram1075_checked

def box27686_17_gram1071 : Tree 12 := .split 1 0x9230 1 7 (-80379861973071) box27686_17_gram1072 box27686_17_gram1073
private theorem box27686_17_gram1071_checked : box27686_17_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1065_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1071_run box27686_17_gram1071_left_eq box27686_17_gram1071_right_eq box27686_17_gram1072_checked box27686_17_gram1073_checked

def box27686_17_gram1065 : Tree 12 := .split 3 0xa051507375a1 3 7 (52111280490072) box27686_17_gram1066 box27686_17_gram1071
theorem box27686_17_gram1065_checked : box27686_17_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1064_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1065_run box27686_17_gram1065_left_eq box27686_17_gram1065_right_eq box27686_17_gram1066_checked box27686_17_gram1071_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
