module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram75_right.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_14_gram83_run0 : Option (Grid 12) := box30597_14_gram83_run0Rows.map Grid.ofRows
private theorem box30597_14_gram83_run0_eq : (box30597_14_gram75_right.bind (run row30597Orientation.signs 1 0xa451)) = box30597_14_gram83_run0 := by decide +kernel

private theorem box30597_14_gram83_run : box30597_14_gram75_right.bind (run row30597Orientation.signs 1 0xa451) = box30597_14_gram83_run0 :=
  box30597_14_gram83_run0_eq

private def box30597_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram83_run0 0 0 1 2 (126001360331785) false).map Grid.toRows)
private def box30597_14_gram83_left : Option (Grid 12) := box30597_14_gram83_leftRows.map Grid.ofRows
private theorem box30597_14_gram83_left_eq : splitChild? row30597Orientation.signs box30597_14_gram83_run0 0 0 1 2 (126001360331785) false = box30597_14_gram83_left := by decide +kernel

private def box30597_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram83_run0 0 0 1 2 (126001360331785) true).map Grid.toRows)
private def box30597_14_gram83_right : Option (Grid 12) := box30597_14_gram83_rightRows.map Grid.ofRows
private theorem box30597_14_gram83_right_eq : splitChild? row30597Orientation.signs box30597_14_gram83_run0 0 0 1 2 (126001360331785) true = box30597_14_gram83_right := by decide +kernel

private def box30597_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram83_left.bind (run row30597Orientation.signs 11 0x97643120647542755471327071526152705260525021))).map Grid.toRows)
private def box30597_14_gram84_run0 : Option (Grid 12) := box30597_14_gram84_run0Rows.map Grid.ofRows
private theorem box30597_14_gram84_run0_eq : (box30597_14_gram83_left.bind (run row30597Orientation.signs 11 0x97643120647542755471327071526152705260525021)) = box30597_14_gram84_run0 := by decide +kernel

private theorem box30597_14_gram84_run : box30597_14_gram83_left.bind (run row30597Orientation.signs 11 0x97643120647542755471327071526152705260525021) = box30597_14_gram84_run0 :=
  box30597_14_gram84_run0_eq

private def box30597_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram84_run0 0 0 1 10 (201422336476003) false).map Grid.toRows)
private def box30597_14_gram84_left : Option (Grid 12) := box30597_14_gram84_leftRows.map Grid.ofRows
private theorem box30597_14_gram84_left_eq : splitChild? row30597Orientation.signs box30597_14_gram84_run0 0 0 1 10 (201422336476003) false = box30597_14_gram84_left := by decide +kernel

private def box30597_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram84_run0 0 0 1 10 (201422336476003) true).map Grid.toRows)
private def box30597_14_gram84_right : Option (Grid 12) := box30597_14_gram84_rightRows.map Grid.ofRows
private theorem box30597_14_gram84_right_eq : splitChild? row30597Orientation.signs box30597_14_gram84_run0 0 0 1 10 (201422336476003) true = box30597_14_gram84_right := by decide +kernel

private def box30597_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram84_left.bind (run row30597Orientation.signs 32 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1637032703160a320321073a890b763b1b3613160a320321063b13270316063b1316063b16370316063b1b370637073a896b7b761a320b1a2b0a2a751a251a051))).map Grid.toRows)
private def box30597_14_gram85_run0 : Option (Grid 12) := box30597_14_gram85_run0Rows.map Grid.ofRows
private theorem box30597_14_gram85_run0_eq : (box30597_14_gram84_left.bind (run row30597Orientation.signs 32 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1637032703160a320321073a890b763b1b3613160a320321063b13270316063b1316063b16370316063b1b370637073a896b7b761a320b1a2b0a2a751a251a051)) = box30597_14_gram85_run0 := by decide +kernel

private def box30597_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram85_run0.bind (run row30597Orientation.signs 32 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1))).map Grid.toRows)
private def box30597_14_gram85_run32 : Option (Grid 12) := box30597_14_gram85_run32Rows.map Grid.ofRows
private theorem box30597_14_gram85_run32_eq : (box30597_14_gram85_run0.bind (run row30597Orientation.signs 32 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1)) = box30597_14_gram85_run32 := by decide +kernel

private def box30597_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram85_run32.bind (run row30597Orientation.signs 13 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1))).map Grid.toRows)
private def box30597_14_gram85_run64 : Option (Grid 12) := box30597_14_gram85_run64Rows.map Grid.ofRows
private theorem box30597_14_gram85_run64_eq : (box30597_14_gram85_run32.bind (run row30597Orientation.signs 13 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1)) = box30597_14_gram85_run64 := by decide +kernel

private theorem box30597_14_gram85_run : box30597_14_gram84_left.bind (run row30597Orientation.signs 77 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1637032703160a320321073a890b763b1b3613160a320321063b13270316063b1316063b16370316063b1b370637073a896b7b761a320b1a2b0a2a751a251a051) = box30597_14_gram85_run64 :=
  run_from_eq row30597Orientation.signs 32 45 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1637032703160a320321073a890b763b1b3613160a320321063b13270316063b1316063b16370316063b1b370637073a896b7b761a320b1a2b0a2a751a251a051 box30597_14_gram85_run0_eq (run_from_eq row30597Orientation.signs 32 13 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1 box30597_14_gram85_run32_eq (box30597_14_gram85_run64_eq))

private def box30597_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram85_run64 0 0 1 2 (119108690937407) false).map Grid.toRows)
private def box30597_14_gram85_left : Option (Grid 12) := box30597_14_gram85_leftRows.map Grid.ofRows
private theorem box30597_14_gram85_left_eq : splitChild? row30597Orientation.signs box30597_14_gram85_run64 0 0 1 2 (119108690937407) false = box30597_14_gram85_left := by decide +kernel

private def box30597_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram85_run64 0 0 1 2 (119108690937407) true).map Grid.toRows)
private def box30597_14_gram85_right : Option (Grid 12) := box30597_14_gram85_rightRows.map Grid.ofRows
private theorem box30597_14_gram85_right_eq : splitChild? row30597Orientation.signs box30597_14_gram85_run64 0 0 1 2 (119108690937407) true = box30597_14_gram85_right := by decide +kernel

private def box30597_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram85_left.bind (run row30597Orientation.signs 32 0xb394b493b4a24371b361b261a42163703160312043b973a84275b4a2b1a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b1a2715261527052605263b1a251a051502132703160a3203210))).map Grid.toRows)
private def box30597_14_gram86_run0 : Option (Grid 12) := box30597_14_gram86_run0Rows.map Grid.ofRows
private theorem box30597_14_gram86_run0_eq : (box30597_14_gram85_left.bind (run row30597Orientation.signs 32 0xb394b493b4a24371b361b261a42163703160312043b973a84275b4a2b1a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b1a2715261527052605263b1a251a051502132703160a3203210)) = box30597_14_gram86_run0 := by decide +kernel

private def box30597_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram86_run0.bind (run row30597Orientation.signs 10 0xb394b493b4a24371b361b261a421637031603120))).map Grid.toRows)
private def box30597_14_gram86_run32 : Option (Grid 12) := box30597_14_gram86_run32Rows.map Grid.ofRows
private theorem box30597_14_gram86_run32_eq : (box30597_14_gram86_run0.bind (run row30597Orientation.signs 10 0xb394b493b4a24371b361b261a421637031603120)) = box30597_14_gram86_run32 := by decide +kernel

private theorem box30597_14_gram86_run : box30597_14_gram85_left.bind (run row30597Orientation.signs 42 0xb394b493b4a24371b361b261a42163703160312043b973a84275b4a2b1a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b1a2715261527052605263b1a251a051502132703160a3203210) = box30597_14_gram86_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xb394b493b4a24371b361b261a42163703160312043b973a84275b4a2b1a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b1a2715261527052605263b1a251a051502132703160a3203210 box30597_14_gram86_run0_eq (box30597_14_gram86_run32_eq)

def box30597_14_gram86 : Tree 12 := .close 42 0xb394b493b4a24371b361b261a42163703160312043b973a84275b4a2b1a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b1a2715261527052605263b1a251a051502132703160a3203210
private theorem box30597_14_gram86_checked : box30597_14_gram86.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram86_run (by decide +kernel)

private def box30597_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram85_right.bind (run row30597Orientation.signs 32 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b093b1a2715261527052605263b1b361b261a251a051502163703270b1603160a3203210))).map Grid.toRows)
private def box30597_14_gram87_run0 : Option (Grid 12) := box30597_14_gram87_run0Rows.map Grid.ofRows
private theorem box30597_14_gram87_run0_eq : (box30597_14_gram85_right.bind (run row30597Orientation.signs 32 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b093b1a2715261527052605263b1b361b261a251a051502163703270b1603160a3203210)) = box30597_14_gram87_run0 := by decide +kernel

private def box30597_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram87_run0.bind (run row30597Orientation.signs 32 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a2))).map Grid.toRows)
private def box30597_14_gram87_run32 : Option (Grid 12) := box30597_14_gram87_run32Rows.map Grid.ofRows
private theorem box30597_14_gram87_run32_eq : (box30597_14_gram87_run0.bind (run row30597Orientation.signs 32 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a2)) = box30597_14_gram87_run32 := by decide +kernel

private def box30597_14_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram87_run32.bind (run row30597Orientation.signs 1 0x7543))).map Grid.toRows)
private def box30597_14_gram87_run64 : Option (Grid 12) := box30597_14_gram87_run64Rows.map Grid.ofRows
private theorem box30597_14_gram87_run64_eq : (box30597_14_gram87_run32.bind (run row30597Orientation.signs 1 0x7543)) = box30597_14_gram87_run64 := by decide +kernel

private theorem box30597_14_gram87_run : box30597_14_gram85_right.bind (run row30597Orientation.signs 65 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b093b1a2715261527052605263b1b361b261a251a051502163703270b1603160a3203210) = box30597_14_gram87_run64 :=
  run_from_eq row30597Orientation.signs 32 33 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b093b1a2715261527052605263b1b361b261a251a051502163703270b1603160a3203210 box30597_14_gram87_run0_eq (run_from_eq row30597Orientation.signs 32 1 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a2 box30597_14_gram87_run32_eq (box30597_14_gram87_run64_eq))

def box30597_14_gram87 : Tree 12 := .close 65 0x7543437154315370316043b973a8a38731b653764375b493b1a263b1b4714371b361b26163705370b7607360b1603160a3203120321043b973a8b093b4a2b1a2b0a263b1b4715471b761b361b261a75163703270b1603160a320321073a8b093b1a2715261527052605263b1b361b261a251a051502163703270b1603160a3203210
private theorem box30597_14_gram87_checked : box30597_14_gram87.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram87_run (by decide +kernel)

def box30597_14_gram85 : Tree 12 := .split 77 0x73a8b09363b1b36163703270b1603160a320321073a8b09363b1b361637032703160a320321073a890b6b09363b1b3616370327031609630a320321073a890b6b09363b1b3616370327031609630a320321073a890b7b09363b1637032703160a320321073a890b763b1b3613160a320321063b13270316063b1316063b16370316063b1b370637073a896b7b761a320b1a2b0a2a751a251a051 1 2 (119108690937407) box30597_14_gram86 box30597_14_gram87
private theorem box30597_14_gram85_checked : box30597_14_gram85.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram85_run box30597_14_gram85_left_eq box30597_14_gram85_right_eq box30597_14_gram86_checked box30597_14_gram87_checked

private def box30597_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram84_right.bind (run row30597Orientation.signs 19 0x81a5327085ba73a8b861b57681a5b7618160a32085a780a7b1a2a762a751a451a251a051a621))).map Grid.toRows)
private def box30597_14_gram88_run0 : Option (Grid 12) := box30597_14_gram88_run0Rows.map Grid.ofRows
private theorem box30597_14_gram88_run0_eq : (box30597_14_gram84_right.bind (run row30597Orientation.signs 19 0x81a5327085ba73a8b861b57681a5b7618160a32085a780a7b1a2a762a751a451a251a051a621)) = box30597_14_gram88_run0 := by decide +kernel

private theorem box30597_14_gram88_run : box30597_14_gram84_right.bind (run row30597Orientation.signs 19 0x81a5327085ba73a8b861b57681a5b7618160a32085a780a7b1a2a762a751a451a251a051a621) = box30597_14_gram88_run0 :=
  box30597_14_gram88_run0_eq

private def box30597_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram88_run0 0 0 1 2 (119108690937407) false).map Grid.toRows)
private def box30597_14_gram88_left : Option (Grid 12) := box30597_14_gram88_leftRows.map Grid.ofRows
private theorem box30597_14_gram88_left_eq : splitChild? row30597Orientation.signs box30597_14_gram88_run0 0 0 1 2 (119108690937407) false = box30597_14_gram88_left := by decide +kernel

private def box30597_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram88_run0 0 0 1 2 (119108690937407) true).map Grid.toRows)
private def box30597_14_gram88_right : Option (Grid 12) := box30597_14_gram88_rightRows.map Grid.ofRows
private theorem box30597_14_gram88_right_eq : splitChild? row30597Orientation.signs box30597_14_gram88_run0 0 0 1 2 (119108690937407) true = box30597_14_gram88_right := by decide +kernel

private def box30597_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram88_left.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5647542759764b1a2a942b8715471b861b761b261b0618061a751a3703270641073a885a781a74076b1a2b0a2a7627152615270526052a251a051a6215021a320))).map Grid.toRows)
private def box30597_14_gram89_run0 : Option (Grid 12) := box30597_14_gram89_run0Rows.map Grid.ofRows
private theorem box30597_14_gram89_run0_eq : (box30597_14_gram88_left.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5647542759764b1a2a942b8715471b861b761b261b0618061a751a3703270641073a885a781a74076b1a2b0a2a7627152615270526052a251a051a6215021a320)) = box30597_14_gram89_run0 := by decide +kernel

private def box30597_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram89_run0.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5))).map Grid.toRows)
private def box30597_14_gram89_run32 : Option (Grid 12) := box30597_14_gram89_run32Rows.map Grid.ofRows
private theorem box30597_14_gram89_run32_eq : (box30597_14_gram89_run0.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5)) = box30597_14_gram89_run32 := by decide +kernel

private def box30597_14_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram89_run32.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370))).map Grid.toRows)
private def box30597_14_gram89_run64 : Option (Grid 12) := box30597_14_gram89_run64Rows.map Grid.ofRows
private theorem box30597_14_gram89_run64_eq : (box30597_14_gram89_run32.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370)) = box30597_14_gram89_run64 := by decide +kernel

private def box30597_14_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram89_run64.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a370537032703160))).map Grid.toRows)
private def box30597_14_gram89_run96 : Option (Grid 12) := box30597_14_gram89_run96Rows.map Grid.ofRows
private theorem box30597_14_gram89_run96_eq : (box30597_14_gram89_run64.bind (run row30597Orientation.signs 32 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a370537032703160)) = box30597_14_gram89_run96 := by decide +kernel

private def box30597_14_gram89_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram89_run96.bind (run row30597Orientation.signs 14 0x81a5a175817585748453714373415370312043b973a885a7a7854385))).map Grid.toRows)
private def box30597_14_gram89_run128 : Option (Grid 12) := box30597_14_gram89_run128Rows.map Grid.ofRows
private theorem box30597_14_gram89_run128_eq : (box30597_14_gram89_run96.bind (run row30597Orientation.signs 14 0x81a5a175817585748453714373415370312043b973a885a7a7854385)) = box30597_14_gram89_run128 := by decide +kernel

private theorem box30597_14_gram89_run : box30597_14_gram88_left.bind (run row30597Orientation.signs 142 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5647542759764b1a2a942b8715471b861b761b261b0618061a751a3703270641073a885a781a74076b1a2b0a2a7627152615270526052a251a051a6215021a320) = box30597_14_gram89_run128 :=
  run_from_eq row30597Orientation.signs 32 110 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5647542759764b1a2a942b8715471b861b761b261b0618061a751a3703270641073a885a781a74076b1a2b0a2a7627152615270526052a251a051a6215021a320 box30597_14_gram89_run0_eq (run_from_eq row30597Orientation.signs 32 78 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5 box30597_14_gram89_run32_eq (run_from_eq row30597Orientation.signs 32 46 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370 box30597_14_gram89_run64_eq (run_from_eq row30597Orientation.signs 32 14 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a370537032703160 box30597_14_gram89_run96_eq (box30597_14_gram89_run128_eq))))

def box30597_14_gram89 : Tree 12 := .close 142 0x81a5a175817585748453714373415370312043b973a885a7a7854385847531747354b4938453b4a2a471b361a3706370537032703160312043b973a885a7a7854385847573548453b4a2b49263b1a471b261b370a3705370327031609230312043b973a892b785a7a7857354b093b4a2b1a263b1a471b370a3705370327031609730312043b973a890b785a7a7857354b093b4a263b1b761b261b370a37032703160312085ba43b973a8a7859764b093b4a2b1a2b0a263b1b861b761b261a42192a08670b370637053703270a320312085ba73a890b781a780a781a5647542759764b1a2a942b8715471b861b761b261b0618061a751a3703270641073a885a781a74076b1a2b0a2a7627152615270526052a251a051a6215021a320
private theorem box30597_14_gram89_checked : box30597_14_gram89.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram89_run (by decide +kernel)

private def box30597_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram88_right.bind (run row30597Orientation.signs 25 0xa1858175857185a781a781a571a5a78585a7a78585bab861867081a780a7a751b1a2a7627152615270526052a25180515021))).map Grid.toRows)
private def box30597_14_gram90_run0 : Option (Grid 12) := box30597_14_gram90_run0Rows.map Grid.ofRows
private theorem box30597_14_gram90_run0_eq : (box30597_14_gram88_right.bind (run row30597Orientation.signs 25 0xa1858175857185a781a781a571a5a78585a7a78585bab861867081a780a7a751b1a2a7627152615270526052a25180515021)) = box30597_14_gram90_run0 := by decide +kernel

private theorem box30597_14_gram90_run : box30597_14_gram88_right.bind (run row30597Orientation.signs 25 0xa1858175857185a781a781a571a5a78585a7a78585bab861867081a780a7a751b1a2a7627152615270526052a25180515021) = box30597_14_gram90_run0 :=
  box30597_14_gram90_run0_eq

def box30597_14_gram90 : Tree 12 := .close 25 0xa1858175857185a781a781a571a5a78585a7a78585bab861867081a780a7a751b1a2a7627152615270526052a25180515021
private theorem box30597_14_gram90_checked : box30597_14_gram90.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram90_run (by decide +kernel)

def box30597_14_gram88 : Tree 12 := .split 19 0x81a5327085ba73a8b861b57681a5b7618160a32085a780a7b1a2a762a751a451a251a051a621 1 2 (119108690937407) box30597_14_gram89 box30597_14_gram90
private theorem box30597_14_gram88_checked : box30597_14_gram88.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram88_run box30597_14_gram88_left_eq box30597_14_gram88_right_eq box30597_14_gram89_checked box30597_14_gram90_checked

def box30597_14_gram84 : Tree 12 := .split 11 0x97643120647542755471327071526152705260525021 1 10 (201422336476003) box30597_14_gram85 box30597_14_gram88
private theorem box30597_14_gram84_checked : box30597_14_gram84.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram84_run box30597_14_gram84_left_eq box30597_14_gram84_right_eq box30597_14_gram85_checked box30597_14_gram88_checked

private def box30597_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram83_right.bind (run row30597Orientation.signs 32 0x85bab861816080a781a5a78585bab861816080a781a5a785806185ba81a5b861b17585bab57681a5b861b761816085a780a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_14_gram91_run0 : Option (Grid 12) := box30597_14_gram91_run0Rows.map Grid.ofRows
private theorem box30597_14_gram91_run0_eq : (box30597_14_gram83_right.bind (run row30597Orientation.signs 32 0x85bab861816080a781a5a78585bab861816080a781a5a785806185ba81a5b861b17585bab57681a5b861b761816085a780a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_14_gram91_run0 := by decide +kernel

private def box30597_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram91_run0.bind (run row30597Orientation.signs 5 0x85bab861816080a781a5))).map Grid.toRows)
private def box30597_14_gram91_run32 : Option (Grid 12) := box30597_14_gram91_run32Rows.map Grid.ofRows
private theorem box30597_14_gram91_run32_eq : (box30597_14_gram91_run0.bind (run row30597Orientation.signs 5 0x85bab861816080a781a5)) = box30597_14_gram91_run32 := by decide +kernel

private theorem box30597_14_gram91_run : box30597_14_gram83_right.bind (run row30597Orientation.signs 37 0x85bab861816080a781a5a78585bab861816080a781a5a785806185ba81a5b861b17585bab57681a5b861b761816085a780a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_14_gram91_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x85bab861816080a781a5a78585bab861816080a781a5a785806185ba81a5b861b17585bab57681a5b861b761816085a780a7b175b571b761a751b1a27152615270526052a251a0515021 box30597_14_gram91_run0_eq (box30597_14_gram91_run32_eq)

private def box30597_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram91_run32 0 0 1 10 (201422336476003) false).map Grid.toRows)
private def box30597_14_gram91_left : Option (Grid 12) := box30597_14_gram91_leftRows.map Grid.ofRows
private theorem box30597_14_gram91_left_eq : splitChild? row30597Orientation.signs box30597_14_gram91_run32 0 0 1 10 (201422336476003) false = box30597_14_gram91_left := by decide +kernel

private def box30597_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram91_run32 0 0 1 10 (201422336476003) true).map Grid.toRows)
private def box30597_14_gram91_right : Option (Grid 12) := box30597_14_gram91_rightRows.map Grid.ofRows
private theorem box30597_14_gram91_right_eq : splitChild? row30597Orientation.signs box30597_14_gram91_run32 0 0 1 10 (201422336476003) true = box30597_14_gram91_right := by decide +kernel

private def box30597_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram91_left.bind (run row30597Orientation.signs 31 0xa175a78171a881a781a571a5a785a1758571a75185a781a571a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5a785b1a2a751a251))).map Grid.toRows)
private def box30597_14_gram92_run0 : Option (Grid 12) := box30597_14_gram92_run0Rows.map Grid.ofRows
private theorem box30597_14_gram92_run0_eq : (box30597_14_gram91_left.bind (run row30597Orientation.signs 31 0xa175a78171a881a781a571a5a785a1758571a75185a781a571a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5a785b1a2a751a251)) = box30597_14_gram92_run0 := by decide +kernel

private theorem box30597_14_gram92_run : box30597_14_gram91_left.bind (run row30597Orientation.signs 31 0xa175a78171a881a781a571a5a785a1758571a75185a781a571a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5a785b1a2a751a251) = box30597_14_gram92_run0 :=
  box30597_14_gram92_run0_eq

def box30597_14_gram92 : Tree 12 := .close 31 0xa175a78171a881a781a571a5a785a1758571a75185a781a571a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5a785b1a2a751a251
private theorem box30597_14_gram92_checked : box30597_14_gram92.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram92_run (by decide +kernel)

private def box30597_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram91_right.bind (run row30597Orientation.signs 12 0x71a881a5857181a781a5a78585a7a78585a181a781a5a751))).map Grid.toRows)
private def box30597_14_gram93_run0 : Option (Grid 12) := box30597_14_gram93_run0Rows.map Grid.ofRows
private theorem box30597_14_gram93_run0_eq : (box30597_14_gram91_right.bind (run row30597Orientation.signs 12 0x71a881a5857181a781a5a78585a7a78585a181a781a5a751)) = box30597_14_gram93_run0 := by decide +kernel

private theorem box30597_14_gram93_run : box30597_14_gram91_right.bind (run row30597Orientation.signs 12 0x71a881a5857181a781a5a78585a7a78585a181a781a5a751) = box30597_14_gram93_run0 :=
  box30597_14_gram93_run0_eq

def box30597_14_gram93 : Tree 12 := .close 12 0x71a881a5857181a781a5a78585a7a78585a181a781a5a751
private theorem box30597_14_gram93_checked : box30597_14_gram93.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram93_run (by decide +kernel)

def box30597_14_gram91 : Tree 12 := .split 37 0x85bab861816080a781a5a78585bab861816080a781a5a785806185ba81a5b861b17585bab57681a5b861b761816085a780a7b175b571b761a751b1a27152615270526052a251a0515021 1 10 (201422336476003) box30597_14_gram92 box30597_14_gram93
private theorem box30597_14_gram91_checked : box30597_14_gram91.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram91_run box30597_14_gram91_left_eq box30597_14_gram91_right_eq box30597_14_gram92_checked box30597_14_gram93_checked

def box30597_14_gram83 : Tree 12 := .split 1 0xa451 1 2 (126001360331785) box30597_14_gram84 box30597_14_gram91
theorem box30597_14_gram83_checked : box30597_14_gram83.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram83_run box30597_14_gram83_left_eq box30597_14_gram83_right_eq box30597_14_gram84_checked box30597_14_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
