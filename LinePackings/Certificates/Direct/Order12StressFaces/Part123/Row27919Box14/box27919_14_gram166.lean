module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram126_right.bind (run row27919Orientation.signs 21 0x70324251213032105471502121303210213032109783b051987021303210978321738073975332717031))).map Grid.toRows)
private def box27919_14_gram166_run0 : Option (Grid 12) := box27919_14_gram166_run0Rows.map Grid.ofRows
private theorem box27919_14_gram166_run0_eq : (box27919_14_gram126_right.bind (run row27919Orientation.signs 21 0x70324251213032105471502121303210213032109783b051987021303210978321738073975332717031)) = box27919_14_gram166_run0 := by decide +kernel

private theorem box27919_14_gram166_run : box27919_14_gram126_right.bind (run row27919Orientation.signs 21 0x70324251213032105471502121303210213032109783b051987021303210978321738073975332717031) = box27919_14_gram166_run0 :=
  box27919_14_gram166_run0_eq

private def box27919_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram166_run0 0 0 1 7 (-88485384113169) false).map Grid.toRows)
private def box27919_14_gram166_left : Option (Grid 12) := box27919_14_gram166_leftRows.map Grid.ofRows
private theorem box27919_14_gram166_left_eq : splitChild? row27919Orientation.signs box27919_14_gram166_run0 0 0 1 7 (-88485384113169) false = box27919_14_gram166_left := by decide +kernel

private def box27919_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram166_run0 0 0 1 7 (-88485384113169) true).map Grid.toRows)
private def box27919_14_gram166_right : Option (Grid 12) := box27919_14_gram166_rightRows.map Grid.ofRows
private theorem box27919_14_gram166_right_eq : splitChild? row27919Orientation.signs box27919_14_gram166_run0 0 0 1 7 (-88485384113169) true = box27919_14_gram166_right := by decide +kernel

private def box27919_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram166_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_14_gram167_run0 : Option (Grid 12) := box27919_14_gram167_run0Rows.map Grid.ofRows
private theorem box27919_14_gram167_run0_eq : (box27919_14_gram166_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_14_gram167_run0 := by decide +kernel

private theorem box27919_14_gram167_run : box27919_14_gram166_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_14_gram167_run0 :=
  box27919_14_gram167_run0_eq

def box27919_14_gram167 : Tree 12 := .close 1 0x3271
private theorem box27919_14_gram167_checked : box27919_14_gram167.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram166_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram167_run (by decide +kernel)

private def box27919_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram166_right.bind (run row27919Orientation.signs 3 0x435054715271))).map Grid.toRows)
private def box27919_14_gram168_run0 : Option (Grid 12) := box27919_14_gram168_run0Rows.map Grid.ofRows
private theorem box27919_14_gram168_run0_eq : (box27919_14_gram166_right.bind (run row27919Orientation.signs 3 0x435054715271)) = box27919_14_gram168_run0 := by decide +kernel

private theorem box27919_14_gram168_run : box27919_14_gram166_right.bind (run row27919Orientation.signs 3 0x435054715271) = box27919_14_gram168_run0 :=
  box27919_14_gram168_run0_eq

private def box27919_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram168_run0 0 0 3 7 (106489766500768) false).map Grid.toRows)
private def box27919_14_gram168_left : Option (Grid 12) := box27919_14_gram168_leftRows.map Grid.ofRows
private theorem box27919_14_gram168_left_eq : splitChild? row27919Orientation.signs box27919_14_gram168_run0 0 0 3 7 (106489766500768) false = box27919_14_gram168_left := by decide +kernel

private def box27919_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram168_run0 0 0 3 7 (106489766500768) true).map Grid.toRows)
private def box27919_14_gram168_right : Option (Grid 12) := box27919_14_gram168_rightRows.map Grid.ofRows
private theorem box27919_14_gram168_right_eq : splitChild? row27919Orientation.signs box27919_14_gram168_run0 0 0 3 7 (106489766500768) true = box27919_14_gram168_right := by decide +kernel

private def box27919_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram168_left.bind (run row27919Orientation.signs 32 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397a395b793b753a543b398a395a394a574a791a29184715397a1948193987394759573927391739073975392534031539791759783987382738073504343717031))).map Grid.toRows)
private def box27919_14_gram169_run0 : Option (Grid 12) := box27919_14_gram169_run0Rows.map Grid.ofRows
private theorem box27919_14_gram169_run0_eq : (box27919_14_gram168_left.bind (run row27919Orientation.signs 32 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397a395b793b753a543b398a395a394a574a791a29184715397a1948193987394759573927391739073975392534031539791759783987382738073504343717031)) = box27919_14_gram169_run0 := by decide +kernel

private def box27919_14_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram169_run0.bind (run row27919Orientation.signs 26 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397))).map Grid.toRows)
private def box27919_14_gram169_run32 : Option (Grid 12) := box27919_14_gram169_run32Rows.map Grid.ofRows
private theorem box27919_14_gram169_run32_eq : (box27919_14_gram169_run0.bind (run row27919Orientation.signs 26 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397)) = box27919_14_gram169_run32 := by decide +kernel

private theorem box27919_14_gram169_run : box27919_14_gram168_left.bind (run row27919Orientation.signs 58 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397a395b793b753a543b398a395a394a574a791a29184715397a1948193987394759573927391739073975392534031539791759783987382738073504343717031) = box27919_14_gram169_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397a395b793b753a543b398a395a394a574a791a29184715397a1948193987394759573927391739073975392534031539791759783987382738073504343717031 box27919_14_gram169_run0_eq (box27919_14_gram169_run32_eq)

private def box27919_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram169_run32 0 0 1 7 (-80139881359248) false).map Grid.toRows)
private def box27919_14_gram169_left : Option (Grid 12) := box27919_14_gram169_leftRows.map Grid.ofRows
private theorem box27919_14_gram169_left_eq : splitChild? row27919Orientation.signs box27919_14_gram169_run32 0 0 1 7 (-80139881359248) false = box27919_14_gram169_left := by decide +kernel

private def box27919_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram169_run32 0 0 1 7 (-80139881359248) true).map Grid.toRows)
private def box27919_14_gram169_right : Option (Grid 12) := box27919_14_gram169_rightRows.map Grid.ofRows
private theorem box27919_14_gram169_right_eq : splitChild? row27919Orientation.signs box27919_14_gram169_run32 0 0 1 7 (-80139881359248) true = box27919_14_gram169_right := by decide +kernel

private def box27919_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram169_left.bind (run row27919Orientation.signs 32 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b78184715271427153215021a59021306320321061a8a395a295b1758193928382739173217390738073a5435043a062a35261526052a842703254714371827152714271327150717031))).map Grid.toRows)
private def box27919_14_gram170_run0 : Option (Grid 12) := box27919_14_gram170_run0Rows.map Grid.ofRows
private theorem box27919_14_gram170_run0_eq : (box27919_14_gram169_left.bind (run row27919Orientation.signs 32 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b78184715271427153215021a59021306320321061a8a395a295b1758193928382739173217390738073a5435043a062a35261526052a842703254714371827152714271327150717031)) = box27919_14_gram170_run0 := by decide +kernel

private def box27919_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram170_run0.bind (run row27919Orientation.signs 32 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b7818471527142715321))).map Grid.toRows)
private def box27919_14_gram170_run32 : Option (Grid 12) := box27919_14_gram170_run32Rows.map Grid.ofRows
private theorem box27919_14_gram170_run32_eq : (box27919_14_gram170_run0.bind (run row27919Orientation.signs 32 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b7818471527142715321)) = box27919_14_gram170_run32 := by decide +kernel

private def box27919_14_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram170_run32.bind (run row27919Orientation.signs 28 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a742763284716371))).map Grid.toRows)
private def box27919_14_gram170_run64 : Option (Grid 12) := box27919_14_gram170_run64Rows.map Grid.ofRows
private theorem box27919_14_gram170_run64_eq : (box27919_14_gram170_run32.bind (run row27919Orientation.signs 28 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a742763284716371)) = box27919_14_gram170_run64 := by decide +kernel

private theorem box27919_14_gram170_run : box27919_14_gram169_left.bind (run row27919Orientation.signs 92 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b78184715271427153215021a59021306320321061a8a395a295b1758193928382739173217390738073a5435043a062a35261526052a842703254714371827152714271327150717031) = box27919_14_gram170_run64 :=
  run_from_eq row27919Orientation.signs 32 60 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b78184715271427153215021a59021306320321061a8a395a295b1758193928382739173217390738073a5435043a062a35261526052a842703254714371827152714271327150717031 box27919_14_gram170_run0_eq (run_from_eq row27919Orientation.signs 32 28 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b7818471527142715321 box27919_14_gram170_run32_eq (box27919_14_gram170_run64_eq))

def box27919_14_gram170 : Tree 12 := .close 92 0x92b8b298b2a682a6ba8692a5a29592a4ba84a574a27494a3a893a7939283987386738273ba639753a5926382a862a362a7427632847163715271427186215321a590618021306320321060a8a395a295a095b4759475a893827361739253a5436182a062a3526052a84281328032b78184715271427153215021a59021306320321061a8a395a295b1758193928382739173217390738073a5435043a062a35261526052a842703254714371827152714271327150717031
private theorem box27919_14_gram170_checked : box27919_14_gram170.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram169_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram170_run (by decide +kernel)

private def box27919_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram169_right.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a1946184a574a893a543a352a842a7918471403192a5a395a29594759175a194a574927381739073807397539453a543a3526152a791547153714371527142717031))).map Grid.toRows)
private def box27919_14_gram171_run0 : Option (Grid 12) := box27919_14_gram171_run0Rows.map Grid.ofRows
private theorem box27919_14_gram171_run0_eq : (box27919_14_gram169_right.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a1946184a574a893a543a352a842a7918471403192a5a395a29594759175a194a574927381739073807397539453a543a3526152a791547153714371527142717031)) = box27919_14_gram171_run0 := by decide +kernel

private def box27919_14_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram171_run0.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a194))).map Grid.toRows)
private def box27919_14_gram171_run32 : Option (Grid 12) := box27919_14_gram171_run32Rows.map Grid.ofRows
private theorem box27919_14_gram171_run32_eq : (box27919_14_gram171_run0.bind (run row27919Orientation.signs 32 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a194)) = box27919_14_gram171_run32 := by decide +kernel

private def box27919_14_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram171_run32.bind (run row27919Orientation.signs 9 0x42a992a5a295a574a793a592a3524271a721))).map Grid.toRows)
private def box27919_14_gram171_run64 : Option (Grid 12) := box27919_14_gram171_run64Rows.map Grid.ofRows
private theorem box27919_14_gram171_run64_eq : (box27919_14_gram171_run32.bind (run row27919Orientation.signs 9 0x42a992a5a295a574a793a592a3524271a721)) = box27919_14_gram171_run64 := by decide +kernel

private theorem box27919_14_gram171_run : box27919_14_gram169_right.bind (run row27919Orientation.signs 73 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a1946184a574a893a543a352a842a7918471403192a5a395a29594759175a194a574927381739073807397539453a543a3526152a791547153714371527142717031) = box27919_14_gram171_run64 :=
  run_from_eq row27919Orientation.signs 32 41 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a1946184a574a893a543a352a842a7918471403192a5a395a29594759175a194a574927381739073807397539453a543a3526152a791547153714371527142717031 box27919_14_gram171_run0_eq (run_from_eq row27919Orientation.signs 32 9 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a194 box27919_14_gram171_run32_eq (box27919_14_gram171_run64_eq))

def box27919_14_gram171 : Tree 12 := .close 73 0x42a992a5a295a574a793a592a3524271a72194a0a74021305297329792a5a395a174a793a253a543a592a062a3526081a590529792a5a395a295a574a793a5436182a062a352608161a892a5a395a295a1946184a574a893a543a352a842a7918471403192a5a395a29594759175a194a574927381739073807397539453a543a3526152a791547153714371527142717031
private theorem box27919_14_gram171_checked : box27919_14_gram171.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram169_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram171_run (by decide +kernel)

def box27919_14_gram169 : Tree 12 := .split 58 0xa395a295a543a395a543a395a543a395a543a891a8b9a395a543ba90a395a094b084a053a543a031b097a395b475b753a543b397a395b793b753a543b398a395a394a574a791a29184715397a1948193987394759573927391739073975392534031539791759783987382738073504343717031 1 7 (-80139881359248) box27919_14_gram170 box27919_14_gram171
private theorem box27919_14_gram169_checked : box27919_14_gram169.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram168_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram169_run box27919_14_gram169_left_eq box27919_14_gram169_right_eq box27919_14_gram170_checked box27919_14_gram171_checked

private def box27919_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram168_right.bind (run row27919Orientation.signs 13 0x21b6b295b1959573917361826152813221309783987382733271))).map Grid.toRows)
private def box27919_14_gram172_run0 : Option (Grid 12) := box27919_14_gram172_run0Rows.map Grid.ofRows
private theorem box27919_14_gram172_run0_eq : (box27919_14_gram168_right.bind (run row27919Orientation.signs 13 0x21b6b295b1959573917361826152813221309783987382733271)) = box27919_14_gram172_run0 := by decide +kernel

private theorem box27919_14_gram172_run : box27919_14_gram168_right.bind (run row27919Orientation.signs 13 0x21b6b295b1959573917361826152813221309783987382733271) = box27919_14_gram172_run0 :=
  box27919_14_gram172_run0_eq

def box27919_14_gram172 : Tree 12 := .close 13 0x21b6b295b1959573917361826152813221309783987382733271
private theorem box27919_14_gram172_checked : box27919_14_gram172.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram172_run (by decide +kernel)

def box27919_14_gram168 : Tree 12 := .split 3 0x435054715271 3 7 (106489766500768) box27919_14_gram169 box27919_14_gram172
private theorem box27919_14_gram168_checked : box27919_14_gram168.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram166_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram168_run box27919_14_gram168_left_eq box27919_14_gram168_right_eq box27919_14_gram169_checked box27919_14_gram172_checked

def box27919_14_gram166 : Tree 12 := .split 21 0x70324251213032105471502121303210213032109783b051987021303210978321738073975332717031 1 7 (-88485384113169) box27919_14_gram167 box27919_14_gram168
theorem box27919_14_gram166_checked : box27919_14_gram166.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram166_run box27919_14_gram166_left_eq box27919_14_gram166_right_eq box27919_14_gram167_checked box27919_14_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
