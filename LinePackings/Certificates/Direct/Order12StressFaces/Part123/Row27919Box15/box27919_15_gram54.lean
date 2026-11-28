module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram53_left.bind (run row27919Orientation.signs 25 0x635221303210213063203210528782b5b375857376b265b2605253412130b2875287b1758573b78154715371437182713271))).map Grid.toRows)
private def box27919_15_gram54_run0 : Option (Grid 12) := box27919_15_gram54_run0Rows.map Grid.ofRows
private theorem box27919_15_gram54_run0_eq : (box27919_15_gram53_left.bind (run row27919Orientation.signs 25 0x635221303210213063203210528782b5b375857376b265b2605253412130b2875287b1758573b78154715371437182713271)) = box27919_15_gram54_run0 := by decide +kernel

private theorem box27919_15_gram54_run : box27919_15_gram53_left.bind (run row27919Orientation.signs 25 0x635221303210213063203210528782b5b375857376b265b2605253412130b2875287b1758573b78154715371437182713271) = box27919_15_gram54_run0 :=
  box27919_15_gram54_run0_eq

private def box27919_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram54_run0 0 0 3 7 (57375125073308) false).map Grid.toRows)
private def box27919_15_gram54_left : Option (Grid 12) := box27919_15_gram54_leftRows.map Grid.ofRows
private theorem box27919_15_gram54_left_eq : splitChild? row27919Orientation.signs box27919_15_gram54_run0 0 0 3 7 (57375125073308) false = box27919_15_gram54_left := by decide +kernel

private def box27919_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram54_run0 0 0 3 7 (57375125073308) true).map Grid.toRows)
private def box27919_15_gram54_right : Option (Grid 12) := box27919_15_gram54_rightRows.map Grid.ofRows
private theorem box27919_15_gram54_right_eq : splitChild? row27919Orientation.signs box27919_15_gram54_run0 0 0 3 7 (57375125073308) true = box27919_15_gram54_right := by decide +kernel

private def box27919_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram54_left.bind (run row27919Orientation.signs 20 0x763263b9b47596739253b352635263b95287b785b37596738573975365b2b3525341403181734371))).map Grid.toRows)
private def box27919_15_gram55_run0 : Option (Grid 12) := box27919_15_gram55_run0Rows.map Grid.ofRows
private theorem box27919_15_gram55_run0_eq : (box27919_15_gram54_left.bind (run row27919Orientation.signs 20 0x763263b9b47596739253b352635263b95287b785b37596738573975365b2b3525341403181734371)) = box27919_15_gram55_run0 := by decide +kernel

private theorem box27919_15_gram55_run : box27919_15_gram54_left.bind (run row27919Orientation.signs 20 0x763263b9b47596739253b352635263b95287b785b37596738573975365b2b3525341403181734371) = box27919_15_gram55_run0 :=
  box27919_15_gram55_run0_eq

private def box27919_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram55_run0 0 0 1 7 (-109108877405060) false).map Grid.toRows)
private def box27919_15_gram55_left : Option (Grid 12) := box27919_15_gram55_leftRows.map Grid.ofRows
private theorem box27919_15_gram55_left_eq : splitChild? row27919Orientation.signs box27919_15_gram55_run0 0 0 1 7 (-109108877405060) false = box27919_15_gram55_left := by decide +kernel

private def box27919_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram55_run0 0 0 1 7 (-109108877405060) true).map Grid.toRows)
private def box27919_15_gram55_right : Option (Grid 12) := box27919_15_gram55_rightRows.map Grid.ofRows
private theorem box27919_15_gram55_right_eq : splitChild? row27919Orientation.signs box27919_15_gram55_run0 0 0 1 7 (-109108877405060) true = box27919_15_gram55_right := by decide +kernel

private def box27919_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram55_left.bind (run row27919Orientation.signs 32 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452a291b2814251a5415341a0415021213064a952876485b175a394a1949673827391738173907360739453925365b2b3527632b781b28154714371827132717031))).map Grid.toRows)
private def box27919_15_gram56_run0 : Option (Grid 12) := box27919_15_gram56_run0Rows.map Grid.ofRows
private theorem box27919_15_gram56_run0_eq : (box27919_15_gram55_left.bind (run row27919Orientation.signs 32 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452a291b2814251a5415341a0415021213064a952876485b175a394a1949673827391738173907360739453925365b2b3527632b781b28154714371827132717031)) = box27919_15_gram56_run0 := by decide +kernel

private def box27919_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram56_run0.bind (run row27919Orientation.signs 20 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452))).map Grid.toRows)
private def box27919_15_gram56_run32 : Option (Grid 12) := box27919_15_gram56_run32Rows.map Grid.ofRows
private theorem box27919_15_gram56_run32_eq : (box27919_15_gram56_run0.bind (run row27919Orientation.signs 20 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452)) = box27919_15_gram56_run32 := by decide +kernel

private theorem box27919_15_gram56_run : box27919_15_gram55_left.bind (run row27919Orientation.signs 52 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452a291b2814251a5415341a0415021213064a952876485b175a394a1949673827391738173907360739453925365b2b3527632b781b28154714371827132717031) = box27919_15_gram56_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452a291b2814251a5415341a0415021213064a952876485b175a394a1949673827391738173907360739453925365b2b3527632b781b28154714371827132717031 box27919_15_gram56_run0_eq (box27919_15_gram56_run32_eq)

def box27919_15_gram56 : Tree 12 := .close 52 0xa563a54365b2a3526352b281a5902130321063b9a395a095b37596a49453a54395b265b2a0626452a291b2814251a5415341a0415021213064a952876485b175a394a1949673827391738173907360739453925365b2b3527632b781b28154714371827132717031
private theorem box27919_15_gram56_checked : box27919_15_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram56_run (by decide +kernel)

private def box27919_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram55_right.bind (run row27919Orientation.signs 32 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a574967385738273907360735073975394539253a54360b2a06263527632a791a291b781b2818471a5415341a04140313270a394a194b084917381738073607394538471547143717031))).map Grid.toRows)
private def box27919_15_gram57_run0 : Option (Grid 12) := box27919_15_gram57_run0Rows.map Grid.ofRows
private theorem box27919_15_gram57_run0_eq : (box27919_15_gram55_right.bind (run row27919Orientation.signs 32 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a574967385738273907360735073975394539253a54360b2a06263527632a791a291b781b2818471a5415341a04140313270a394a194b084917381738073607394538471547143717031)) = box27919_15_gram57_run0 := by decide +kernel

private def box27919_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram57_run0.bind (run row27919Orientation.signs 32 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a5749673857382739073))).map Grid.toRows)
private def box27919_15_gram57_run32 : Option (Grid 12) := box27919_15_gram57_run32Rows.map Grid.ofRows
private theorem box27919_15_gram57_run32_eq : (box27919_15_gram57_run0.bind (run row27919Orientation.signs 32 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a5749673857382739073)) = box27919_15_gram57_run32 := by decide +kernel

private def box27919_15_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram57_run32.bind (run row27919Orientation.signs 15 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5))).map Grid.toRows)
private def box27919_15_gram57_run64 : Option (Grid 12) := box27919_15_gram57_run64Rows.map Grid.ofRows
private theorem box27919_15_gram57_run64_eq : (box27919_15_gram57_run32.bind (run row27919Orientation.signs 15 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5)) = box27919_15_gram57_run64 := by decide +kernel

private theorem box27919_15_gram57_run : box27919_15_gram55_right.bind (run row27919Orientation.signs 79 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a574967385738273907360735073975394539253a54360b2a06263527632a791a291b781b2818471a5415341a04140313270a394a194b084917381738073607394538471547143717031) = box27919_15_gram57_run64 :=
  run_from_eq row27919Orientation.signs 32 47 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a574967385738273907360735073975394539253a54360b2a06263527632a791a291b781b2818471a5415341a04140313270a394a194b084917381738073607394538471547143717031 box27919_15_gram57_run0_eq (run_from_eq row27919Orientation.signs 32 15 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a5749673857382739073 box27919_15_gram57_run32_eq (box27919_15_gram57_run64_eq))

def box27919_15_gram57 : Tree 12 := .close 79 0xa0545493a5639453a54395b265b2a062a352635294a0a590b29063a592a5a395a295b084a593657360739253a54365b260b2a062a3527632b2815021a590213063b9528792a6a395a295a095b475b375a394b084a574967385738273907360735073975394539253a54360b2a06263527632a791a291b781b2818471a5415341a04140313270a394a194b084917381738073607394538471547143717031
private theorem box27919_15_gram57_checked : box27919_15_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram57_run (by decide +kernel)

def box27919_15_gram55 : Tree 12 := .split 20 0x763263b9b47596739253b352635263b95287b785b37596738573975365b2b3525341403181734371 1 7 (-109108877405060) box27919_15_gram56 box27919_15_gram57
private theorem box27919_15_gram55_checked : box27919_15_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram55_run box27919_15_gram55_left_eq box27919_15_gram55_right_eq box27919_15_gram56_checked box27919_15_gram57_checked

private def box27919_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram54_right.bind (run row27919Orientation.signs 27 0x9253635250212130321063b99673827365b263527632b2812130321063b9967365b2b281213063b952879673857381739753b3523271))).map Grid.toRows)
private def box27919_15_gram58_run0 : Option (Grid 12) := box27919_15_gram58_run0Rows.map Grid.ofRows
private theorem box27919_15_gram58_run0_eq : (box27919_15_gram54_right.bind (run row27919Orientation.signs 27 0x9253635250212130321063b99673827365b263527632b2812130321063b9967365b2b281213063b952879673857381739753b3523271)) = box27919_15_gram58_run0 := by decide +kernel

private theorem box27919_15_gram58_run : box27919_15_gram54_right.bind (run row27919Orientation.signs 27 0x9253635250212130321063b99673827365b263527632b2812130321063b9967365b2b281213063b952879673857381739753b3523271) = box27919_15_gram58_run0 :=
  box27919_15_gram58_run0_eq

private def box27919_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram58_run0 0 0 1 7 (-109108877405060) false).map Grid.toRows)
private def box27919_15_gram58_left : Option (Grid 12) := box27919_15_gram58_leftRows.map Grid.ofRows
private theorem box27919_15_gram58_left_eq : splitChild? row27919Orientation.signs box27919_15_gram58_run0 0 0 1 7 (-109108877405060) false = box27919_15_gram58_left := by decide +kernel

private def box27919_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram58_run0 0 0 1 7 (-109108877405060) true).map Grid.toRows)
private def box27919_15_gram58_right : Option (Grid 12) := box27919_15_gram58_rightRows.map Grid.ofRows
private theorem box27919_15_gram58_right_eq : splitChild? row27919Orientation.signs box27919_15_gram58_run0 0 0 1 7 (-109108877405060) true = box27919_15_gram58_right := by decide +kernel

private def box27919_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram58_left.bind (run row27919Orientation.signs 32 0x43b994a6b475b37596a496739753945395b2645263527632b781b28142515341213063b964a95287b375b17596738173975394536453925395b265b2b3527632b781b2815471437182713271))).map Grid.toRows)
private def box27919_15_gram59_run0 : Option (Grid 12) := box27919_15_gram59_run0Rows.map Grid.ofRows
private theorem box27919_15_gram59_run0_eq : (box27919_15_gram58_left.bind (run row27919Orientation.signs 32 0x43b994a6b475b37596a496739753945395b2645263527632b781b28142515341213063b964a95287b375b17596738173975394536453925395b265b2b3527632b781b2815471437182713271)) = box27919_15_gram59_run0 := by decide +kernel

private def box27919_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram59_run0.bind (run row27919Orientation.signs 6 0x43b994a6b475b37596a49673))).map Grid.toRows)
private def box27919_15_gram59_run32 : Option (Grid 12) := box27919_15_gram59_run32Rows.map Grid.ofRows
private theorem box27919_15_gram59_run32_eq : (box27919_15_gram59_run0.bind (run row27919Orientation.signs 6 0x43b994a6b475b37596a49673)) = box27919_15_gram59_run32 := by decide +kernel

private theorem box27919_15_gram59_run : box27919_15_gram58_left.bind (run row27919Orientation.signs 38 0x43b994a6b475b37596a496739753945395b2645263527632b781b28142515341213063b964a95287b375b17596738173975394536453925395b265b2b3527632b781b2815471437182713271) = box27919_15_gram59_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x43b994a6b475b37596a496739753945395b2645263527632b781b28142515341213063b964a95287b375b17596738173975394536453925395b265b2b3527632b781b2815471437182713271 box27919_15_gram59_run0_eq (box27919_15_gram59_run32_eq)

def box27919_15_gram59 : Tree 12 := .close 38 0x43b994a6b475b37596a496739753945395b2645263527632b781b28142515341213063b964a95287b375b17596738173975394536453925395b265b2b3527632b781b2815471437182713271
private theorem box27919_15_gram59_checked : box27919_15_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram59_run (by decide +kernel)

private def box27919_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram58_right.bind (run row27919Orientation.signs 32 0x53a6a395a543a3526352a590a395a095a54365b2a062a291a541a041a3b95287b375a1948573917390736073975394539253ba427632a291b481b2818471425153414031b475a194917381739453547143717031))).map Grid.toRows)
private def box27919_15_gram60_run0 : Option (Grid 12) := box27919_15_gram60_run0Rows.map Grid.ofRows
private theorem box27919_15_gram60_run0_eq : (box27919_15_gram58_right.bind (run row27919Orientation.signs 32 0x53a6a395a543a3526352a590a395a095a54365b2a062a291a541a041a3b95287b375a1948573917390736073975394539253ba427632a291b481b2818471425153414031b475a194917381739453547143717031)) = box27919_15_gram60_run0 := by decide +kernel

private def box27919_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram60_run0.bind (run row27919Orientation.signs 10 0x53a6a395a543a3526352a590a395a095a54365b2))).map Grid.toRows)
private def box27919_15_gram60_run32 : Option (Grid 12) := box27919_15_gram60_run32Rows.map Grid.ofRows
private theorem box27919_15_gram60_run32_eq : (box27919_15_gram60_run0.bind (run row27919Orientation.signs 10 0x53a6a395a543a3526352a590a395a095a54365b2)) = box27919_15_gram60_run32 := by decide +kernel

private theorem box27919_15_gram60_run : box27919_15_gram58_right.bind (run row27919Orientation.signs 42 0x53a6a395a543a3526352a590a395a095a54365b2a062a291a541a041a3b95287b375a1948573917390736073975394539253ba427632a291b481b2818471425153414031b475a194917381739453547143717031) = box27919_15_gram60_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x53a6a395a543a3526352a590a395a095a54365b2a062a291a541a041a3b95287b375a1948573917390736073975394539253ba427632a291b481b2818471425153414031b475a194917381739453547143717031 box27919_15_gram60_run0_eq (box27919_15_gram60_run32_eq)

def box27919_15_gram60 : Tree 12 := .close 42 0x53a6a395a543a3526352a590a395a095a54365b2a062a291a541a041a3b95287b375a1948573917390736073975394539253ba427632a291b481b2818471425153414031b475a194917381739453547143717031
private theorem box27919_15_gram60_checked : box27919_15_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram60_run (by decide +kernel)

def box27919_15_gram58 : Tree 12 := .split 27 0x9253635250212130321063b99673827365b263527632b2812130321063b9967365b2b281213063b952879673857381739753b3523271 1 7 (-109108877405060) box27919_15_gram59 box27919_15_gram60
private theorem box27919_15_gram58_checked : box27919_15_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram58_run box27919_15_gram58_left_eq box27919_15_gram58_right_eq box27919_15_gram59_checked box27919_15_gram60_checked

def box27919_15_gram54 : Tree 12 := .split 25 0x635221303210213063203210528782b5b375857376b265b2605253412130b2875287b1758573b78154715371437182713271 3 7 (57375125073308) box27919_15_gram55 box27919_15_gram58
theorem box27919_15_gram54_checked : box27919_15_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram54_run box27919_15_gram54_left_eq box27919_15_gram54_right_eq box27919_15_gram55_checked box27919_15_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
