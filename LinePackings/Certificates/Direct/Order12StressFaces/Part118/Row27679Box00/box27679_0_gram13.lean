module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_0_gram13_run : box27679_0_gram11_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram11_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram11_right

private def box27679_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram11_right 0 0 3 4 (163309421201130) false).map Grid.toRows)
private def box27679_0_gram13_left : Option (Grid 12) := box27679_0_gram13_leftRows.map Grid.ofRows
private theorem box27679_0_gram13_left_eq : splitChild? row27679Orientation.signs box27679_0_gram11_right 0 0 3 4 (163309421201130) false = box27679_0_gram13_left := by decide +kernel

private def box27679_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram11_right 0 0 3 4 (163309421201130) true).map Grid.toRows)
private def box27679_0_gram13_right : Option (Grid 12) := box27679_0_gram13_rightRows.map Grid.ofRows
private theorem box27679_0_gram13_right_eq : splitChild? row27679Orientation.signs box27679_0_gram11_right 0 0 3 4 (163309421201130) true = box27679_0_gram13_right := by decide +kernel

private def box27679_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram13_left.bind (run row27679Orientation.signs 4 0xb184b19391435431))).map Grid.toRows)
private def box27679_0_gram14_run0 : Option (Grid 12) := box27679_0_gram14_run0Rows.map Grid.ofRows
private theorem box27679_0_gram14_run0_eq : (box27679_0_gram13_left.bind (run row27679Orientation.signs 4 0xb184b19391435431)) = box27679_0_gram14_run0 := by decide +kernel

private theorem box27679_0_gram14_run : box27679_0_gram13_left.bind (run row27679Orientation.signs 4 0xb184b19391435431) = box27679_0_gram14_run0 :=
  box27679_0_gram14_run0_eq

private def box27679_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram14_run0 0 0 1 7 (-124124680017888) false).map Grid.toRows)
private def box27679_0_gram14_left : Option (Grid 12) := box27679_0_gram14_leftRows.map Grid.ofRows
private theorem box27679_0_gram14_left_eq : splitChild? row27679Orientation.signs box27679_0_gram14_run0 0 0 1 7 (-124124680017888) false = box27679_0_gram14_left := by decide +kernel

private def box27679_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram14_run0 0 0 1 7 (-124124680017888) true).map Grid.toRows)
private def box27679_0_gram14_right : Option (Grid 12) := box27679_0_gram14_rightRows.map Grid.ofRows
private theorem box27679_0_gram14_right_eq : splitChild? row27679Orientation.signs box27679_0_gram14_run0 0 0 1 7 (-124124680017888) true = box27679_0_gram14_right := by decide +kernel

private def box27679_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram14_left.bind (run row27679Orientation.signs 4 0xb781547182717531))).map Grid.toRows)
private def box27679_0_gram15_run0 : Option (Grid 12) := box27679_0_gram15_run0Rows.map Grid.ofRows
private theorem box27679_0_gram15_run0_eq : (box27679_0_gram14_left.bind (run row27679Orientation.signs 4 0xb781547182717531)) = box27679_0_gram15_run0 := by decide +kernel

private theorem box27679_0_gram15_run : box27679_0_gram14_left.bind (run row27679Orientation.signs 4 0xb781547182717531) = box27679_0_gram15_run0 :=
  box27679_0_gram15_run0_eq

private def box27679_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram15_run0 0 0 3 4 (142885472278972) false).map Grid.toRows)
private def box27679_0_gram15_left : Option (Grid 12) := box27679_0_gram15_leftRows.map Grid.ofRows
private theorem box27679_0_gram15_left_eq : splitChild? row27679Orientation.signs box27679_0_gram15_run0 0 0 3 4 (142885472278972) false = box27679_0_gram15_left := by decide +kernel

private def box27679_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram15_run0 0 0 3 4 (142885472278972) true).map Grid.toRows)
private def box27679_0_gram15_right : Option (Grid 12) := box27679_0_gram15_rightRows.map Grid.ofRows
private theorem box27679_0_gram15_right_eq : splitChild? row27679Orientation.signs box27679_0_gram15_run0 0 0 3 4 (142885472278972) true = box27679_0_gram15_right := by decide +kernel

private def box27679_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram15_left.bind (run row27679Orientation.signs 28 0x75a3a32121303210a397a387a9715341a82121303210a175a172547197402130321075ba2173b54391433271754173415341704154314031))).map Grid.toRows)
private def box27679_0_gram16_run0 : Option (Grid 12) := box27679_0_gram16_run0Rows.map Grid.ofRows
private theorem box27679_0_gram16_run0_eq : (box27679_0_gram15_left.bind (run row27679Orientation.signs 28 0x75a3a32121303210a397a387a9715341a82121303210a175a172547197402130321075ba2173b54391433271754173415341704154314031)) = box27679_0_gram16_run0 := by decide +kernel

private theorem box27679_0_gram16_run : box27679_0_gram15_left.bind (run row27679Orientation.signs 28 0x75a3a32121303210a397a387a9715341a82121303210a175a172547197402130321075ba2173b54391433271754173415341704154314031) = box27679_0_gram16_run0 :=
  box27679_0_gram16_run0_eq

def box27679_0_gram16 : Tree 12 := .close 28 0x75a3a32121303210a397a387a9715341a82121303210a175a172547197402130321075ba2173b54391433271754173415341704154314031
private theorem box27679_0_gram16_checked : box27679_0_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram16_run (by decide +kernel)

private def box27679_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram15_right.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b5845471a82175ba85a72197b7939273b543a1725471a82197409140321075baa8972197b793b5439031984097409140b384b084b083914390438043734170414031))).map Grid.toRows)
private def box27679_0_gram17_run0 : Option (Grid 12) := box27679_0_gram17_run0Rows.map Grid.ofRows
private theorem box27679_0_gram17_run0_eq : (box27679_0_gram15_right.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b5845471a82175ba85a72197b7939273b543a1725471a82197409140321075baa8972197b793b5439031984097409140b384b084b083914390438043734170414031)) = box27679_0_gram17_run0 := by decide +kernel

private def box27679_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram17_run0.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b584))).map Grid.toRows)
private def box27679_0_gram17_run32 : Option (Grid 12) := box27679_0_gram17_run32Rows.map Grid.ofRows
private theorem box27679_0_gram17_run32_eq : (box27679_0_gram17_run0.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b584)) = box27679_0_gram17_run32 := by decide +kernel

private def box27679_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram17_run32.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051))).map Grid.toRows)
private def box27679_0_gram17_run64 : Option (Grid 12) := box27679_0_gram17_run64Rows.map Grid.ofRows
private theorem box27679_0_gram17_run64_eq : (box27679_0_gram17_run32.bind (run row27679Orientation.signs 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051)) = box27679_0_gram17_run64 := by decide +kernel

private theorem box27679_0_gram17_run : box27679_0_gram15_right.bind (run row27679Orientation.signs 96 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b5845471a82175ba85a72197b7939273b543a1725471a82197409140321075baa8972197b793b5439031984097409140b384b084b083914390438043734170414031) = box27679_0_gram17_run64 :=
  run_from_eq row27679Orientation.signs 32 64 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b5845471a82175ba85a72197b7939273b543a1725471a82197409140321075baa8972197b793b5439031984097409140b384b084b083914390438043734170414031 box27679_0_gram17_run0_eq (run_from_eq row27679Orientation.signs 32 32 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b584 box27679_0_gram17_run32_eq (box27679_0_gram17_run64_eq))

def box27679_0_gram17 : Tree 12 := .close 96 0xb0a4b084a054a07380737062547173517541a3415431a4b0b49075bab5a7a387a087a4756094b584b084a854b054a0547054907376536453547153717351a051705150415431b790b49075bab5a785a7b7a5a475a175b084a854b054b790b490b54075baa475b584b054547153415041903175ba85a7b584547175ba85a7b5845471a82175ba85a72197b7939273b543a1725471a82197409140321075baa8972197b793b5439031984097409140b384b084b083914390438043734170414031
private theorem box27679_0_gram17_checked : box27679_0_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram17_run (by decide +kernel)

def box27679_0_gram15 : Tree 12 := .split 4 0xb781547182717531 3 4 (142885472278972) box27679_0_gram16 box27679_0_gram17
private theorem box27679_0_gram15_checked : box27679_0_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram15_run box27679_0_gram15_left_eq box27679_0_gram15_right_eq box27679_0_gram16_checked box27679_0_gram17_checked

private theorem box27679_0_gram18_run : box27679_0_gram14_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram14_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram14_right

private def box27679_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram14_right 0 0 3 4 (142885472278972) false).map Grid.toRows)
private def box27679_0_gram18_left : Option (Grid 12) := box27679_0_gram18_leftRows.map Grid.ofRows
private theorem box27679_0_gram18_left_eq : splitChild? row27679Orientation.signs box27679_0_gram14_right 0 0 3 4 (142885472278972) false = box27679_0_gram18_left := by decide +kernel

private def box27679_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram14_right 0 0 3 4 (142885472278972) true).map Grid.toRows)
private def box27679_0_gram18_right : Option (Grid 12) := box27679_0_gram18_rightRows.map Grid.ofRows
private theorem box27679_0_gram18_right_eq : splitChild? row27679Orientation.signs box27679_0_gram14_right 0 0 3 4 (142885472278972) true = box27679_0_gram18_right := by decide +kernel

private def box27679_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram18_left.bind (run row27679Orientation.signs 14 0x3210219797407563984391439043804375417341b041704154314031))).map Grid.toRows)
private def box27679_0_gram19_run0 : Option (Grid 12) := box27679_0_gram19_run0Rows.map Grid.ofRows
private theorem box27679_0_gram19_run0_eq : (box27679_0_gram18_left.bind (run row27679Orientation.signs 14 0x3210219797407563984391439043804375417341b041704154314031)) = box27679_0_gram19_run0 := by decide +kernel

private theorem box27679_0_gram19_run : box27679_0_gram18_left.bind (run row27679Orientation.signs 14 0x3210219797407563984391439043804375417341b041704154314031) = box27679_0_gram19_run0 :=
  box27679_0_gram19_run0_eq

private def box27679_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram19_run0 0 0 1 7 (-113073199823490) false).map Grid.toRows)
private def box27679_0_gram19_left : Option (Grid 12) := box27679_0_gram19_leftRows.map Grid.ofRows
private theorem box27679_0_gram19_left_eq : splitChild? row27679Orientation.signs box27679_0_gram19_run0 0 0 1 7 (-113073199823490) false = box27679_0_gram19_left := by decide +kernel

private def box27679_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram19_run0 0 0 1 7 (-113073199823490) true).map Grid.toRows)
private def box27679_0_gram19_right : Option (Grid 12) := box27679_0_gram19_rightRows.map Grid.ofRows
private theorem box27679_0_gram19_right_eq : splitChild? row27679Orientation.signs box27679_0_gram19_run0 0 0 1 7 (-113073199823490) true = box27679_0_gram19_right := by decide +kernel

private def box27679_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram19_left.bind (run row27679Orientation.signs 25 0x71a5a174a4535471534175baa397a387a8219740b54021303210b0848273217380735043b781547182713271754173417041))).map Grid.toRows)
private def box27679_0_gram20_run0 : Option (Grid 12) := box27679_0_gram20_run0Rows.map Grid.ofRows
private theorem box27679_0_gram20_run0_eq : (box27679_0_gram19_left.bind (run row27679Orientation.signs 25 0x71a5a174a4535471534175baa397a387a8219740b54021303210b0848273217380735043b781547182713271754173417041)) = box27679_0_gram20_run0 := by decide +kernel

private theorem box27679_0_gram20_run : box27679_0_gram19_left.bind (run row27679Orientation.signs 25 0x71a5a174a4535471534175baa397a387a8219740b54021303210b0848273217380735043b781547182713271754173417041) = box27679_0_gram20_run0 :=
  box27679_0_gram20_run0_eq

def box27679_0_gram20 : Tree 12 := .close 25 0x71a5a174a4535471534175baa397a387a8219740b54021303210b0848273217380735043b781547182713271754173417041
private theorem box27679_0_gram20_checked : box27679_0_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram20_run (by decide +kernel)

private def box27679_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram19_right.bind (run row27679Orientation.signs 32 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471a821b54021303210a397a387b184b0848193987382738471534150418531974021303210a8978193987354717031984097402130807375633271734170417031))).map Grid.toRows)
private def box27679_0_gram21_run0 : Option (Grid 12) := box27679_0_gram21_run0Rows.map Grid.ofRows
private theorem box27679_0_gram21_run0_eq : (box27679_0_gram19_right.bind (run row27679Orientation.signs 32 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471a821b54021303210a397a387b184b0848193987382738471534150418531974021303210a8978193987354717031984097402130807375633271734170417031)) = box27679_0_gram21_run0 := by decide +kernel

private def box27679_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram21_run0.bind (run row27679Orientation.signs 31 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471))).map Grid.toRows)
private def box27679_0_gram21_run32 : Option (Grid 12) := box27679_0_gram21_run32Rows.map Grid.ofRows
private theorem box27679_0_gram21_run32_eq : (box27679_0_gram21_run0.bind (run row27679Orientation.signs 31 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471)) = box27679_0_gram21_run32 := by decide +kernel

private theorem box27679_0_gram21_run : box27679_0_gram19_right.bind (run row27679Orientation.signs 63 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471a821b54021303210a397a387b184b0848193987382738471534150418531974021303210a8978193987354717031984097402130807375633271734170417031) = box27679_0_gram21_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471a821b54021303210a397a387b184b0848193987382738471534150418531974021303210a8978193987354717031984097402130807375633271734170417031 box27679_0_gram21_run0_eq (box27679_0_gram21_run32_eq)

def box27679_0_gram21 : Tree 12 := .close 63 0xb0a4a084a854b054a05454a38573a073a453b04375a1a4715471b341a341534185a7b1a5a475a175b584a17475a3a453547175ba85a7a387a473b7818471a821b54021303210a397a387b184b0848193987382738471534150418531974021303210a8978193987354717031984097402130807375633271734170417031
private theorem box27679_0_gram21_checked : box27679_0_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram21_run (by decide +kernel)

def box27679_0_gram19 : Tree 12 := .split 14 0x3210219797407563984391439043804375417341b041704154314031 1 7 (-113073199823490) box27679_0_gram20 box27679_0_gram21
private theorem box27679_0_gram19_checked : box27679_0_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram19_run box27679_0_gram19_left_eq box27679_0_gram19_right_eq box27679_0_gram20_checked box27679_0_gram21_checked

private def box27679_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram18_right.bind (run row27679Orientation.signs 5 0xb384b083904380434031))).map Grid.toRows)
private def box27679_0_gram22_run0 : Option (Grid 12) := box27679_0_gram22_run0Rows.map Grid.ofRows
private theorem box27679_0_gram22_run0_eq : (box27679_0_gram18_right.bind (run row27679Orientation.signs 5 0xb384b083904380434031)) = box27679_0_gram22_run0 := by decide +kernel

private theorem box27679_0_gram22_run : box27679_0_gram18_right.bind (run row27679Orientation.signs 5 0xb384b083904380434031) = box27679_0_gram22_run0 :=
  box27679_0_gram22_run0_eq

private def box27679_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram22_run0 0 0 1 7 (-113073199823490) false).map Grid.toRows)
private def box27679_0_gram22_left : Option (Grid 12) := box27679_0_gram22_leftRows.map Grid.ofRows
private theorem box27679_0_gram22_left_eq : splitChild? row27679Orientation.signs box27679_0_gram22_run0 0 0 1 7 (-113073199823490) false = box27679_0_gram22_left := by decide +kernel

private def box27679_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram22_run0 0 0 1 7 (-113073199823490) true).map Grid.toRows)
private def box27679_0_gram22_right : Option (Grid 12) := box27679_0_gram22_rightRows.map Grid.ofRows
private theorem box27679_0_gram22_right_eq : splitChild? row27679Orientation.signs box27679_0_gram22_run0 0 0 1 7 (-113073199823490) true = box27679_0_gram22_right := by decide +kernel

private def box27679_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram22_left.bind (run row27679Orientation.signs 31 0x75bab5405471504175bab540547175bab5405471504175bab543547175baa387b543547175baa897b793b5435471984097403210b0842173807373417041))).map Grid.toRows)
private def box27679_0_gram23_run0 : Option (Grid 12) := box27679_0_gram23_run0Rows.map Grid.ofRows
private theorem box27679_0_gram23_run0_eq : (box27679_0_gram22_left.bind (run row27679Orientation.signs 31 0x75bab5405471504175bab540547175bab5405471504175bab543547175baa387b543547175baa897b793b5435471984097403210b0842173807373417041)) = box27679_0_gram23_run0 := by decide +kernel

private theorem box27679_0_gram23_run : box27679_0_gram22_left.bind (run row27679Orientation.signs 31 0x75bab5405471504175bab540547175bab5405471504175bab543547175baa387b543547175baa897b793b5435471984097403210b0842173807373417041) = box27679_0_gram23_run0 :=
  box27679_0_gram23_run0_eq

private def box27679_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram23_run0 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram23_left : Option (Grid 12) := box27679_0_gram23_leftRows.map Grid.ofRows
private theorem box27679_0_gram23_left_eq : splitChild? row27679Orientation.signs box27679_0_gram23_run0 0 0 3 4 (153097446740051) false = box27679_0_gram23_left := by decide +kernel

private def box27679_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram23_run0 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram23_right : Option (Grid 12) := box27679_0_gram23_rightRows.map Grid.ofRows
private theorem box27679_0_gram23_right_eq : splitChild? row27679Orientation.signs box27679_0_gram23_run0 0 0 3 4 (153097446740051) true = box27679_0_gram23_right := by decide +kernel

private def box27679_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram23_left.bind (run row27679Orientation.signs 32 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173a453a97195715471a8219270327098409740b54091408130213075baa397a387b084b793a47380739843b5439143904380435471327175417341704154314031))).map Grid.toRows)
private def box27679_0_gram24_run0 : Option (Grid 12) := box27679_0_gram24_run0Rows.map Grid.ofRows
private theorem box27679_0_gram24_run0_eq : (box27679_0_gram23_left.bind (run row27679Orientation.signs 32 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173a453a97195715471a8219270327098409740b54091408130213075baa397a387b084b793a47380739843b5439143904380435471327175417341704154314031)) = box27679_0_gram24_run0 := by decide +kernel

private def box27679_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram24_run0.bind (run row27679Orientation.signs 30 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173))).map Grid.toRows)
private def box27679_0_gram24_run32 : Option (Grid 12) := box27679_0_gram24_run32Rows.map Grid.ofRows
private theorem box27679_0_gram24_run32_eq : (box27679_0_gram24_run0.bind (run row27679Orientation.signs 30 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173)) = box27679_0_gram24_run32 := by decide +kernel

private theorem box27679_0_gram24_run : box27679_0_gram23_left.bind (run row27679Orientation.signs 62 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173a453a97195715471a8219270327098409740b54091408130213075baa397a387b084b793a47380739843b5439143904380435471327175417341704154314031) = box27679_0_gram24_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173a453a97195715471a8219270327098409740b54091408130213075baa397a387b084b793a47380739843b5439143904380435471327175417341704154314031 box27679_0_gram24_run0_eq (box27679_0_gram24_run32_eq)

def box27679_0_gram24 : Tree 12 := .close 62 0x80748054705475a38493a35298b1528184715471a3715371a34175baa1b885a7a897a3875296b1a5a475a175b184a17475a3b7938193987382732173a453a97195715471a8219270327098409740b54091408130213075baa397a387b084b793a47380739843b5439143904380435471327175417341704154314031
private theorem box27679_0_gram24_checked : box27679_0_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram24_run (by decide +kernel)

private def box27679_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram23_right.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a175b584756376325471b490b19075ba85a7a8976397b79375637632327098409740b54075bab384b084b7938073b5439143904380435471734170414031))).map Grid.toRows)
private def box27679_0_gram25_run0 : Option (Grid 12) := box27679_0_gram25_run0Rows.map Grid.ofRows
private theorem box27679_0_gram25_run0_eq : (box27679_0_gram23_right.bind (run row27679Orientation.signs 32 0xb1a7b197b7a5a175b584756376325471b490b19075ba85a7a8976397b79375637632327098409740b54075bab384b084b7938073b5439143904380435471734170414031)) = box27679_0_gram25_run0 := by decide +kernel

private def box27679_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram25_run0.bind (run row27679Orientation.signs 2 0xb1a7b197))).map Grid.toRows)
private def box27679_0_gram25_run32 : Option (Grid 12) := box27679_0_gram25_run32Rows.map Grid.ofRows
private theorem box27679_0_gram25_run32_eq : (box27679_0_gram25_run0.bind (run row27679Orientation.signs 2 0xb1a7b197)) = box27679_0_gram25_run32 := by decide +kernel

private theorem box27679_0_gram25_run : box27679_0_gram23_right.bind (run row27679Orientation.signs 34 0xb1a7b197b7a5a175b584756376325471b490b19075ba85a7a8976397b79375637632327098409740b54075bab384b084b7938073b5439143904380435471734170414031) = box27679_0_gram25_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xb1a7b197b7a5a175b584756376325471b490b19075ba85a7a8976397b79375637632327098409740b54075bab384b084b7938073b5439143904380435471734170414031 box27679_0_gram25_run0_eq (box27679_0_gram25_run32_eq)

def box27679_0_gram25 : Tree 12 := .close 34 0xb1a7b197b7a5a175b584756376325471b490b19075ba85a7a8976397b79375637632327098409740b54075bab384b084b7938073b5439143904380435471734170414031
private theorem box27679_0_gram25_checked : box27679_0_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram25_run (by decide +kernel)

def box27679_0_gram23 : Tree 12 := .split 31 0x75bab5405471504175bab540547175bab5405471504175bab543547175baa387b543547175baa897b793b5435471984097403210b0842173807373417041 3 4 (153097446740051) box27679_0_gram24 box27679_0_gram25
private theorem box27679_0_gram23_checked : box27679_0_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram23_run box27679_0_gram23_left_eq box27679_0_gram23_right_eq box27679_0_gram24_checked box27679_0_gram25_checked

private def box27679_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram22_right.bind (run row27679Orientation.signs 5 0x32707653547173417041))).map Grid.toRows)
private def box27679_0_gram26_run0 : Option (Grid 12) := box27679_0_gram26_run0Rows.map Grid.ofRows
private theorem box27679_0_gram26_run0_eq : (box27679_0_gram22_right.bind (run row27679Orientation.signs 5 0x32707653547173417041)) = box27679_0_gram26_run0 := by decide +kernel

private theorem box27679_0_gram26_run : box27679_0_gram22_right.bind (run row27679Orientation.signs 5 0x32707653547173417041) = box27679_0_gram26_run0 :=
  box27679_0_gram26_run0_eq

private def box27679_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram26_run0 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram26_left : Option (Grid 12) := box27679_0_gram26_leftRows.map Grid.ofRows
private theorem box27679_0_gram26_left_eq : splitChild? row27679Orientation.signs box27679_0_gram26_run0 0 0 3 4 (153097446740051) false = box27679_0_gram26_left := by decide +kernel

private def box27679_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram26_run0 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram26_right : Option (Grid 12) := box27679_0_gram26_rightRows.map Grid.ofRows
private theorem box27679_0_gram26_right_eq : splitChild? row27679Orientation.signs box27679_0_gram26_run0 0 0 3 4 (153097446740051) true = box27679_0_gram26_right := by decide +kernel

private def box27679_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram26_left.bind (run row27679Orientation.signs 32 0x91b881a7b1a5a175a17475a37563a453b54376325471a82175bab398a3976397a387b79381939873a473827321737632a821327098409740b5409140a387b084827381732173807398439143904373417041504154314031))).map Grid.toRows)
private def box27679_0_gram27_run0 : Option (Grid 12) := box27679_0_gram27_run0Rows.map Grid.ofRows
private theorem box27679_0_gram27_run0_eq : (box27679_0_gram26_left.bind (run row27679Orientation.signs 32 0x91b881a7b1a5a175a17475a37563a453b54376325471a82175bab398a3976397a387b79381939873a473827321737632a821327098409740b5409140a387b084827381732173807398439143904373417041504154314031)) = box27679_0_gram27_run0 := by decide +kernel

private def box27679_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram27_run0.bind (run row27679Orientation.signs 12 0x91b881a7b1a5a175a17475a37563a453b54376325471a821))).map Grid.toRows)
private def box27679_0_gram27_run32 : Option (Grid 12) := box27679_0_gram27_run32Rows.map Grid.ofRows
private theorem box27679_0_gram27_run32_eq : (box27679_0_gram27_run0.bind (run row27679Orientation.signs 12 0x91b881a7b1a5a175a17475a37563a453b54376325471a821)) = box27679_0_gram27_run32 := by decide +kernel

private theorem box27679_0_gram27_run : box27679_0_gram26_left.bind (run row27679Orientation.signs 44 0x91b881a7b1a5a175a17475a37563a453b54376325471a82175bab398a3976397a387b79381939873a473827321737632a821327098409740b5409140a387b084827381732173807398439143904373417041504154314031) = box27679_0_gram27_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x91b881a7b1a5a175a17475a37563a453b54376325471a82175bab398a3976397a387b79381939873a473827321737632a821327098409740b5409140a387b084827381732173807398439143904373417041504154314031 box27679_0_gram27_run0_eq (box27679_0_gram27_run32_eq)

def box27679_0_gram27 : Tree 12 := .close 44 0x91b881a7b1a5a175a17475a37563a453b54376325471a82175bab398a3976397a387b79381939873a473827321737632a821327098409740b5409140a387b084827381732173807398439143904373417041504154314031
private theorem box27679_0_gram27_checked : box27679_0_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram27_run (by decide +kernel)

private def box27679_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram26_right.bind (run row27679Orientation.signs 32 0xa673a653a371a321a387a175217475a375637632a132a821427075baa39763974297a387b79382732173b5437632927032709740b38481739043734170414031))).map Grid.toRows)
private def box27679_0_gram28_run0 : Option (Grid 12) := box27679_0_gram28_run0Rows.map Grid.ofRows
private theorem box27679_0_gram28_run0_eq : (box27679_0_gram26_right.bind (run row27679Orientation.signs 32 0xa673a653a371a321a387a175217475a375637632a132a821427075baa39763974297a387b79382732173b5437632927032709740b38481739043734170414031)) = box27679_0_gram28_run0 := by decide +kernel

private theorem box27679_0_gram28_run : box27679_0_gram26_right.bind (run row27679Orientation.signs 32 0xa673a653a371a321a387a175217475a375637632a132a821427075baa39763974297a387b79382732173b5437632927032709740b38481739043734170414031) = box27679_0_gram28_run0 :=
  box27679_0_gram28_run0_eq

def box27679_0_gram28 : Tree 12 := .close 32 0xa673a653a371a321a387a175217475a375637632a132a821427075baa39763974297a387b79382732173b5437632927032709740b38481739043734170414031
private theorem box27679_0_gram28_checked : box27679_0_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram28_run (by decide +kernel)

def box27679_0_gram26 : Tree 12 := .split 5 0x32707653547173417041 3 4 (153097446740051) box27679_0_gram27 box27679_0_gram28
private theorem box27679_0_gram26_checked : box27679_0_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram26_run box27679_0_gram26_left_eq box27679_0_gram26_right_eq box27679_0_gram27_checked box27679_0_gram28_checked

def box27679_0_gram22 : Tree 12 := .split 5 0xb384b083904380434031 1 7 (-113073199823490) box27679_0_gram23 box27679_0_gram26
private theorem box27679_0_gram22_checked : box27679_0_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram22_run box27679_0_gram22_left_eq box27679_0_gram22_right_eq box27679_0_gram23_checked box27679_0_gram26_checked

def box27679_0_gram18 : Tree 12 := .split 0 0x0 3 4 (142885472278972) box27679_0_gram19 box27679_0_gram22
private theorem box27679_0_gram18_checked : box27679_0_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram18_run box27679_0_gram18_left_eq box27679_0_gram18_right_eq box27679_0_gram19_checked box27679_0_gram22_checked

def box27679_0_gram14 : Tree 12 := .split 4 0xb184b19391435431 1 7 (-124124680017888) box27679_0_gram15 box27679_0_gram18
private theorem box27679_0_gram14_checked : box27679_0_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram14_run box27679_0_gram14_left_eq box27679_0_gram14_right_eq box27679_0_gram15_checked box27679_0_gram18_checked

private def box27679_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram13_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_0_gram29_run0 : Option (Grid 12) := box27679_0_gram29_run0Rows.map Grid.ofRows
private theorem box27679_0_gram29_run0_eq : (box27679_0_gram13_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_0_gram29_run0 := by decide +kernel

private theorem box27679_0_gram29_run : box27679_0_gram13_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_0_gram29_run0 :=
  box27679_0_gram29_run0_eq

private def box27679_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram29_run0 0 0 1 7 (-124124680017888) false).map Grid.toRows)
private def box27679_0_gram29_left : Option (Grid 12) := box27679_0_gram29_leftRows.map Grid.ofRows
private theorem box27679_0_gram29_left_eq : splitChild? row27679Orientation.signs box27679_0_gram29_run0 0 0 1 7 (-124124680017888) false = box27679_0_gram29_left := by decide +kernel

private def box27679_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram29_run0 0 0 1 7 (-124124680017888) true).map Grid.toRows)
private def box27679_0_gram29_right : Option (Grid 12) := box27679_0_gram29_rightRows.map Grid.ofRows
private theorem box27679_0_gram29_right_eq : splitChild? row27679Orientation.signs box27679_0_gram29_run0 0 0 1 7 (-124124680017888) true = box27679_0_gram29_right := by decide +kernel

private def box27679_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram29_left.bind (run row27679Orientation.signs 3 0x547173417531))).map Grid.toRows)
private def box27679_0_gram30_run0 : Option (Grid 12) := box27679_0_gram30_run0Rows.map Grid.ofRows
private theorem box27679_0_gram30_run0_eq : (box27679_0_gram29_left.bind (run row27679Orientation.signs 3 0x547173417531)) = box27679_0_gram30_run0 := by decide +kernel

private theorem box27679_0_gram30_run : box27679_0_gram29_left.bind (run row27679Orientation.signs 3 0x547173417531) = box27679_0_gram30_run0 :=
  box27679_0_gram30_run0_eq

private def box27679_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram30_run0 0 0 3 4 (180310621332441) false).map Grid.toRows)
private def box27679_0_gram30_left : Option (Grid 12) := box27679_0_gram30_leftRows.map Grid.ofRows
private theorem box27679_0_gram30_left_eq : splitChild? row27679Orientation.signs box27679_0_gram30_run0 0 0 3 4 (180310621332441) false = box27679_0_gram30_left := by decide +kernel

private def box27679_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram30_run0 0 0 3 4 (180310621332441) true).map Grid.toRows)
private def box27679_0_gram30_right : Option (Grid 12) := box27679_0_gram30_rightRows.map Grid.ofRows
private theorem box27679_0_gram30_right_eq : splitChild? row27679Orientation.signs box27679_0_gram30_run0 0 0 3 4 (180310621332441) true = box27679_0_gram30_right := by decide +kernel

private def box27679_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram30_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584b084a854b05485715471b49075bab5a7b7a5a475b584b05450738571547175bab5848571547175bab79390739740b540b084b083847390438043704150414031))).map Grid.toRows)
private def box27679_0_gram31_run0 : Option (Grid 12) := box27679_0_gram31_run0Rows.map Grid.ofRows
private theorem box27679_0_gram31_run0_eq : (box27679_0_gram30_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584b084a854b05485715471b49075bab5a7b7a5a475b584b05450738571547175bab5848571547175bab79390739740b540b084b083847390438043704150414031)) = box27679_0_gram31_run0 := by decide +kernel

private def box27679_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram31_run0.bind (run row27679Orientation.signs 12 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584))).map Grid.toRows)
private def box27679_0_gram31_run32 : Option (Grid 12) := box27679_0_gram31_run32Rows.map Grid.ofRows
private theorem box27679_0_gram31_run32_eq : (box27679_0_gram31_run0.bind (run row27679Orientation.signs 12 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584)) = box27679_0_gram31_run32 := by decide +kernel

private theorem box27679_0_gram31_run : box27679_0_gram30_left.bind (run row27679Orientation.signs 44 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584b084a854b05485715471b49075bab5a7b7a5a475b584b05450738571547175bab5848571547175bab79390739740b540b084b083847390438043704150414031) = box27679_0_gram31_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584b084a854b05485715471b49075bab5a7b7a5a475b584b05450738571547175bab5848571547175bab79390739740b540b084b083847390438043704150414031 box27679_0_gram31_run0_eq (box27679_0_gram31_run32_eq)

def box27679_0_gram31 : Tree 12 := .close 44 0xa875a8b485b4b5a45471b49075baa4b8b5a7b7a5a475b584b084a854b05485715471b49075bab5a7b7a5a475b584b05450738571547175bab5848571547175bab79390739740b540b084b083847390438043704150414031
private theorem box27679_0_gram31_checked : box27679_0_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram31_run (by decide +kernel)

private def box27679_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram30_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_0_gram32_run0 : Option (Grid 12) := box27679_0_gram32_run0Rows.map Grid.ofRows
private theorem box27679_0_gram32_run0_eq : (box27679_0_gram30_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_0_gram32_run0 := by decide +kernel

private theorem box27679_0_gram32_run : box27679_0_gram30_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_0_gram32_run0 :=
  box27679_0_gram32_run0_eq

def box27679_0_gram32 : Tree 12 := .close 1 0x4173
private theorem box27679_0_gram32_checked : box27679_0_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram32_run (by decide +kernel)

def box27679_0_gram30 : Tree 12 := .split 3 0x547173417531 3 4 (180310621332441) box27679_0_gram31 box27679_0_gram32
private theorem box27679_0_gram30_checked : box27679_0_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram30_run box27679_0_gram30_left_eq box27679_0_gram30_right_eq box27679_0_gram31_checked box27679_0_gram32_checked

private def box27679_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram29_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_0_gram33_run0 : Option (Grid 12) := box27679_0_gram33_run0Rows.map Grid.ofRows
private theorem box27679_0_gram33_run0_eq : (box27679_0_gram29_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_0_gram33_run0 := by decide +kernel

private theorem box27679_0_gram33_run : box27679_0_gram29_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_0_gram33_run0 :=
  box27679_0_gram33_run0_eq

private def box27679_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram33_run0 0 0 3 4 (182911187307070) false).map Grid.toRows)
private def box27679_0_gram33_left : Option (Grid 12) := box27679_0_gram33_leftRows.map Grid.ofRows
private theorem box27679_0_gram33_left_eq : splitChild? row27679Orientation.signs box27679_0_gram33_run0 0 0 3 4 (182911187307070) false = box27679_0_gram33_left := by decide +kernel

private def box27679_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram33_run0 0 0 3 4 (182911187307070) true).map Grid.toRows)
private def box27679_0_gram33_right : Option (Grid 12) := box27679_0_gram33_rightRows.map Grid.ofRows
private theorem box27679_0_gram33_right_eq : splitChild? row27679Orientation.signs box27679_0_gram33_run0 0 0 3 4 (182911187307070) true = box27679_0_gram33_right := by decide +kernel

private def box27679_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram33_left.bind (run row27679Orientation.signs 6 0xb084b0839143804350414031))).map Grid.toRows)
private def box27679_0_gram34_run0 : Option (Grid 12) := box27679_0_gram34_run0Rows.map Grid.ofRows
private theorem box27679_0_gram34_run0_eq : (box27679_0_gram33_left.bind (run row27679Orientation.signs 6 0xb084b0839143804350414031)) = box27679_0_gram34_run0 := by decide +kernel

private theorem box27679_0_gram34_run : box27679_0_gram33_left.bind (run row27679Orientation.signs 6 0xb084b0839143804350414031) = box27679_0_gram34_run0 :=
  box27679_0_gram34_run0_eq

private def box27679_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram34_run0 0 0 1 7 (-113073199823490) false).map Grid.toRows)
private def box27679_0_gram34_left : Option (Grid 12) := box27679_0_gram34_leftRows.map Grid.ofRows
private theorem box27679_0_gram34_left_eq : splitChild? row27679Orientation.signs box27679_0_gram34_run0 0 0 1 7 (-113073199823490) false = box27679_0_gram34_left := by decide +kernel

private def box27679_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram34_run0 0 0 1 7 (-113073199823490) true).map Grid.toRows)
private def box27679_0_gram34_right : Option (Grid 12) := box27679_0_gram34_rightRows.map Grid.ofRows
private theorem box27679_0_gram34_right_eq : splitChild? row27679Orientation.signs box27679_0_gram34_run0 0 0 1 7 (-113073199823490) true = box27679_0_gram34_right := by decide +kernel

private def box27679_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram34_left.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba85a7a397b5845471a821974075ba85a7b7932173907375637632a82132709740b540914075bab793217390735041703132709740b540a3875471827173417041))).map Grid.toRows)
private def box27679_0_gram35_run0 : Option (Grid 12) := box27679_0_gram35_run0Rows.map Grid.ofRows
private theorem box27679_0_gram35_run0_eq : (box27679_0_gram34_left.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba85a7a397b5845471a821974075ba85a7b7932173907375637632a82132709740b540914075bab793217390735041703132709740b540a3875471827173417041)) = box27679_0_gram35_run0 := by decide +kernel

private def box27679_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram35_run0.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba))).map Grid.toRows)
private def box27679_0_gram35_run32 : Option (Grid 12) := box27679_0_gram35_run32Rows.map Grid.ofRows
private theorem box27679_0_gram35_run32_eq : (box27679_0_gram35_run0.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba)) = box27679_0_gram35_run32 := by decide +kernel

private def box27679_0_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram35_run32.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a854607375637653))).map Grid.toRows)
private def box27679_0_gram35_run64 : Option (Grid 12) := box27679_0_gram35_run64Rows.map Grid.ofRows
private theorem box27679_0_gram35_run64_eq : (box27679_0_gram35_run32.bind (run row27679Orientation.signs 32 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a854607375637653)) = box27679_0_gram35_run64 := by decide +kernel

private def box27679_0_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram35_run64.bind (run row27679Orientation.signs 24 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8))).map Grid.toRows)
private def box27679_0_gram35_run96 : Option (Grid 12) := box27679_0_gram35_run96Rows.map Grid.ofRows
private theorem box27679_0_gram35_run96_eq : (box27679_0_gram35_run64.bind (run row27679Orientation.signs 24 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8)) = box27679_0_gram35_run96 := by decide +kernel

private theorem box27679_0_gram35_run : box27679_0_gram34_left.bind (run row27679Orientation.signs 120 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba85a7a397b5845471a821974075ba85a7b7932173907375637632a82132709740b540914075bab793217390735041703132709740b540a3875471827173417041) = box27679_0_gram35_run96 :=
  run_from_eq row27679Orientation.signs 32 88 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba85a7a397b5845471a821974075ba85a7b7932173907375637632a82132709740b540914075bab793217390735041703132709740b540a3875471827173417041 box27679_0_gram35_run0_eq (run_from_eq row27679Orientation.signs 32 56 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba box27679_0_gram35_run32_eq (run_from_eq row27679Orientation.signs 32 24 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a854607375637653 box27679_0_gram35_run64_eq (box27679_0_gram35_run96_eq)))

def box27679_0_gram35 : Tree 12 := .close 120 0xa0b9b0a770969076b7a5a965a065b793b083a673907360735073765360727062763295713270a940974075baa4b8a3b8b5a7b3a763973276b7a5a375b584a854a354a05460737563765370627632a47154715371504175baa4b8a3b885a76397a087a175b584a374a85460737563765360727632a471547175ba85a76397a175b584a8547653a4715471a07175ba85a7a175b584547175ba85a7b5845471a82175ba85a7b58475a3b793a132547175ba85a7a397b5845471a821974075ba85a7b7932173907375637632a82132709740b540914075bab793217390735041703132709740b540a3875471827173417041
private theorem box27679_0_gram35_checked : box27679_0_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram35_run (by decide +kernel)

private def box27679_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram34_right.bind (run row27679Orientation.signs 3 0x327073417041))).map Grid.toRows)
private def box27679_0_gram36_run0 : Option (Grid 12) := box27679_0_gram36_run0Rows.map Grid.ofRows
private theorem box27679_0_gram36_run0_eq : (box27679_0_gram34_right.bind (run row27679Orientation.signs 3 0x327073417041)) = box27679_0_gram36_run0 := by decide +kernel

private theorem box27679_0_gram36_run : box27679_0_gram34_right.bind (run row27679Orientation.signs 3 0x327073417041) = box27679_0_gram36_run0 :=
  box27679_0_gram36_run0_eq

private def box27679_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram36_run0 0 0 3 4 (173110304254100) false).map Grid.toRows)
private def box27679_0_gram36_left : Option (Grid 12) := box27679_0_gram36_leftRows.map Grid.ofRows
private theorem box27679_0_gram36_left_eq : splitChild? row27679Orientation.signs box27679_0_gram36_run0 0 0 3 4 (173110304254100) false = box27679_0_gram36_left := by decide +kernel

private def box27679_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram36_run0 0 0 3 4 (173110304254100) true).map Grid.toRows)
private def box27679_0_gram36_right : Option (Grid 12) := box27679_0_gram36_rightRows.map Grid.ofRows
private theorem box27679_0_gram36_right_eq : splitChild? row27679Orientation.signs box27679_0_gram36_run0 0 0 3 4 (173110304254100) true = box27679_0_gram36_right := by decide +kernel

private def box27679_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram36_left.bind (run row27679Orientation.signs 31 0xa187a8b4a173a132a471a821a321b490a175b08475a375637632a13275baa3976397b793b5437632547132709740a3872173756390437632734170414031))).map Grid.toRows)
private def box27679_0_gram37_run0 : Option (Grid 12) := box27679_0_gram37_run0Rows.map Grid.ofRows
private theorem box27679_0_gram37_run0_eq : (box27679_0_gram36_left.bind (run row27679Orientation.signs 31 0xa187a8b4a173a132a471a821a321b490a175b08475a375637632a13275baa3976397b793b5437632547132709740a3872173756390437632734170414031)) = box27679_0_gram37_run0 := by decide +kernel

private theorem box27679_0_gram37_run : box27679_0_gram36_left.bind (run row27679Orientation.signs 31 0xa187a8b4a173a132a471a821a321b490a175b08475a375637632a13275baa3976397b793b5437632547132709740a3872173756390437632734170414031) = box27679_0_gram37_run0 :=
  box27679_0_gram37_run0_eq

def box27679_0_gram37 : Tree 12 := .close 31 0xa187a8b4a173a132a471a821a321b490a175b08475a375637632a13275baa3976397b793b5437632547132709740a3872173756390437632734170414031
private theorem box27679_0_gram37_checked : box27679_0_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram37_run (by decide +kernel)

private def box27679_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram36_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a175b58475a375637632a13275ba85a7a897a3976397217375637632b790b490b190327098409740b540a387b084b1938473914390438043734170414031))).map Grid.toRows)
private def box27679_0_gram38_run0 : Option (Grid 12) := box27679_0_gram38_run0Rows.map Grid.ofRows
private theorem box27679_0_gram38_run0_eq : (box27679_0_gram36_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a175b58475a375637632a13275ba85a7a897a3976397217375637632b790b490b190327098409740b540a387b084b1938473914390438043734170414031)) = box27679_0_gram38_run0 := by decide +kernel

private def box27679_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram38_run0.bind (run row27679Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box27679_0_gram38_run32 : Option (Grid 12) := box27679_0_gram38_run32Rows.map Grid.ofRows
private theorem box27679_0_gram38_run32_eq : (box27679_0_gram38_run0.bind (run row27679Orientation.signs 1 0xb1a7)) = box27679_0_gram38_run32 := by decide +kernel

private theorem box27679_0_gram38_run : box27679_0_gram36_right.bind (run row27679Orientation.signs 33 0xb1a7b7a5a175b58475a375637632a13275ba85a7a897a3976397217375637632b790b490b190327098409740b540a387b084b1938473914390438043734170414031) = box27679_0_gram38_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xb1a7b7a5a175b58475a375637632a13275ba85a7a897a3976397217375637632b790b490b190327098409740b540a387b084b1938473914390438043734170414031 box27679_0_gram38_run0_eq (box27679_0_gram38_run32_eq)

def box27679_0_gram38 : Tree 12 := .close 33 0xb1a7b7a5a175b58475a375637632a13275ba85a7a897a3976397217375637632b790b490b190327098409740b540a387b084b1938473914390438043734170414031
private theorem box27679_0_gram38_checked : box27679_0_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram38_run (by decide +kernel)

def box27679_0_gram36 : Tree 12 := .split 3 0x327073417041 3 4 (173110304254100) box27679_0_gram37 box27679_0_gram38
private theorem box27679_0_gram36_checked : box27679_0_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram36_run box27679_0_gram36_left_eq box27679_0_gram36_right_eq box27679_0_gram37_checked box27679_0_gram38_checked

def box27679_0_gram34 : Tree 12 := .split 6 0xb084b0839143804350414031 1 7 (-113073199823490) box27679_0_gram35 box27679_0_gram36
private theorem box27679_0_gram34_checked : box27679_0_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram34_run box27679_0_gram34_left_eq box27679_0_gram34_right_eq box27679_0_gram35_checked box27679_0_gram36_checked

private def box27679_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram33_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_0_gram39_run0 : Option (Grid 12) := box27679_0_gram39_run0Rows.map Grid.ofRows
private theorem box27679_0_gram39_run0_eq : (box27679_0_gram33_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_0_gram39_run0 := by decide +kernel

private theorem box27679_0_gram39_run : box27679_0_gram33_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_0_gram39_run0 :=
  box27679_0_gram39_run0_eq

def box27679_0_gram39 : Tree 12 := .close 1 0x4173
private theorem box27679_0_gram39_checked : box27679_0_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram39_run (by decide +kernel)

def box27679_0_gram33 : Tree 12 := .split 1 0x5471 3 4 (182911187307070) box27679_0_gram34 box27679_0_gram39
private theorem box27679_0_gram33_checked : box27679_0_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram33_run box27679_0_gram33_left_eq box27679_0_gram33_right_eq box27679_0_gram34_checked box27679_0_gram39_checked

def box27679_0_gram29 : Tree 12 := .split 1 0xb384 1 7 (-124124680017888) box27679_0_gram30 box27679_0_gram33
private theorem box27679_0_gram29_checked : box27679_0_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram29_run box27679_0_gram29_left_eq box27679_0_gram29_right_eq box27679_0_gram30_checked box27679_0_gram33_checked

def box27679_0_gram13 : Tree 12 := .split 0 0x0 3 4 (163309421201130) box27679_0_gram14 box27679_0_gram29
theorem box27679_0_gram13_checked : box27679_0_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram13_run box27679_0_gram13_left_eq box27679_0_gram13_right_eq box27679_0_gram14_checked box27679_0_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
