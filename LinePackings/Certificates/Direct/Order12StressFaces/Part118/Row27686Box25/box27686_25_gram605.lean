module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram604_left.bind (run row27686Orientation.signs 14 0x63208493605252739831503140313270a073914375a1537143717031))).map Grid.toRows)
private def box27686_25_gram605_run0 : Option (Grid 12) := box27686_25_gram605_run0Rows.map Grid.ofRows
private theorem box27686_25_gram605_run0_eq : (box27686_25_gram604_left.bind (run row27686Orientation.signs 14 0x63208493605252739831503140313270a073914375a1537143717031)) = box27686_25_gram605_run0 := by decide +kernel

private theorem box27686_25_gram605_run : box27686_25_gram604_left.bind (run row27686Orientation.signs 14 0x63208493605252739831503140313270a073914375a1537143717031) = box27686_25_gram605_run0 :=
  box27686_25_gram605_run0_eq

private def box27686_25_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram605_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram605_left : Option (Grid 12) := box27686_25_gram605_leftRows.map Grid.ofRows
private theorem box27686_25_gram605_left_eq : splitChild? row27686Orientation.signs box27686_25_gram605_run0 0 0 1 10 (129175673960916) false = box27686_25_gram605_left := by decide +kernel

private def box27686_25_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram605_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram605_right : Option (Grid 12) := box27686_25_gram605_rightRows.map Grid.ofRows
private theorem box27686_25_gram605_right_eq : splitChild? row27686Orientation.signs box27686_25_gram605_run0 0 0 1 10 (129175673960916) true = box27686_25_gram605_right := by decide +kernel

private def box27686_25_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram605_left.bind (run row27686Orientation.signs 22 0x804190a3849398408493a9836352a9409840632080a352736052809184715371a04187a3527375a1a471a371))).map Grid.toRows)
private def box27686_25_gram606_run0 : Option (Grid 12) := box27686_25_gram606_run0Rows.map Grid.ofRows
private theorem box27686_25_gram606_run0_eq : (box27686_25_gram605_left.bind (run row27686Orientation.signs 22 0x804190a3849398408493a9836352a9409840632080a352736052809184715371a04187a3527375a1a471a371)) = box27686_25_gram606_run0 := by decide +kernel

private theorem box27686_25_gram606_run : box27686_25_gram605_left.bind (run row27686Orientation.signs 22 0x804190a3849398408493a9836352a9409840632080a352736052809184715371a04187a3527375a1a471a371) = box27686_25_gram606_run0 :=
  box27686_25_gram606_run0_eq

private def box27686_25_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram606_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram606_left : Option (Grid 12) := box27686_25_gram606_leftRows.map Grid.ofRows
private theorem box27686_25_gram606_left_eq : splitChild? row27686Orientation.signs box27686_25_gram606_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram606_left := by decide +kernel

private def box27686_25_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram606_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram606_right : Option (Grid 12) := box27686_25_gram606_rightRows.map Grid.ofRows
private theorem box27686_25_gram606_right_eq : splitChild? row27686Orientation.signs box27686_25_gram606_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram606_right := by decide +kernel

private def box27686_25_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram606_left.bind (run row27686Orientation.signs 32 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b39861a59873827381732173a653635296a153718741a04140313270974061a5a67597a387a375a38493a9835273a653914363527632a37153714371703132709840))).map Grid.toRows)
private def box27686_25_gram607_run0 : Option (Grid 12) := box27686_25_gram607_run0Rows.map Grid.ofRows
private theorem box27686_25_gram607_run0_eq : (box27686_25_gram606_left.bind (run row27686Orientation.signs 32 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b39861a59873827381732173a653635296a153718741a04140313270974061a5a67597a387a375a38493a9835273a653914363527632a37153714371703132709840)) = box27686_25_gram607_run0 := by decide +kernel

private def box27686_25_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram607_run0.bind (run row27686Orientation.signs 21 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b398))).map Grid.toRows)
private def box27686_25_gram607_run32 : Option (Grid 12) := box27686_25_gram607_run32Rows.map Grid.ofRows
private theorem box27686_25_gram607_run32_eq : (box27686_25_gram607_run0.bind (run row27686Orientation.signs 21 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b398)) = box27686_25_gram607_run32 := by decide +kernel

private theorem box27686_25_gram607_run : box27686_25_gram606_left.bind (run row27686Orientation.signs 53 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b39861a59873827381732173a653635296a153718741a04140313270974061a5a67597a387a375a38493a9835273a653914363527632a37153714371703132709840) = box27686_25_gram607_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b39861a59873827381732173a653635296a153718741a04140313270974061a5a67597a387a375a38493a9835273a653914363527632a37153714371703132709840 box27686_25_gram607_run0_eq (box27686_25_gram607_run32_eq)

def box27686_25_gram607 : Tree 12 := .close 53 0x529696a5a693527395626352321063b996b892a398739573a273527321738621a9409740321086b9b39861a59873827381732173a653635296a153718741a04140313270974061a5a67597a387a375a38493a9835273a653914363527632a37153714371703132709840
private theorem box27686_25_gram607_checked : box27686_25_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram607_run (by decide +kernel)

private def box27686_25_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram606_right.bind (run row27686Orientation.signs 32 0xa965a6939562967063b996b8a6758621b39861a592a398739573a273827381732173a6537653635260523270974097a387a390a3a9835273a371874170313270))).map Grid.toRows)
private def box27686_25_gram608_run0 : Option (Grid 12) := box27686_25_gram608_run0Rows.map Grid.ofRows
private theorem box27686_25_gram608_run0_eq : (box27686_25_gram606_right.bind (run row27686Orientation.signs 32 0xa965a6939562967063b996b8a6758621b39861a592a398739573a273827381732173a6537653635260523270974097a387a390a3a9835273a371874170313270)) = box27686_25_gram608_run0 := by decide +kernel

private theorem box27686_25_gram608_run : box27686_25_gram606_right.bind (run row27686Orientation.signs 32 0xa965a6939562967063b996b8a6758621b39861a592a398739573a273827381732173a6537653635260523270974097a387a390a3a9835273a371874170313270) = box27686_25_gram608_run0 :=
  box27686_25_gram608_run0_eq

def box27686_25_gram608 : Tree 12 := .close 32 0xa965a6939562967063b996b8a6758621b39861a592a398739573a273827381732173a6537653635260523270974097a387a390a3a9835273a371874170313270
private theorem box27686_25_gram608_checked : box27686_25_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram608_run (by decide +kernel)

def box27686_25_gram606 : Tree 12 := .split 22 0x804190a3849398408493a9836352a9409840632080a352736052809184715371a04187a3527375a1a471a371 3 7 (-21638808480306) box27686_25_gram607 box27686_25_gram608
private theorem box27686_25_gram606_checked : box27686_25_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram606_run box27686_25_gram606_left_eq box27686_25_gram606_right_eq box27686_25_gram607_checked box27686_25_gram608_checked

private def box27686_25_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram605_right.bind (run row27686Orientation.signs 6 0x8471a04187a375a1a471a371))).map Grid.toRows)
private def box27686_25_gram609_run0 : Option (Grid 12) := box27686_25_gram609_run0Rows.map Grid.ofRows
private theorem box27686_25_gram609_run0_eq : (box27686_25_gram605_right.bind (run row27686Orientation.signs 6 0x8471a04187a375a1a471a371)) = box27686_25_gram609_run0 := by decide +kernel

private theorem box27686_25_gram609_run : box27686_25_gram605_right.bind (run row27686Orientation.signs 6 0x8471a04187a375a1a471a371) = box27686_25_gram609_run0 :=
  box27686_25_gram609_run0_eq

private def box27686_25_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram609_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram609_left : Option (Grid 12) := box27686_25_gram609_leftRows.map Grid.ofRows
private theorem box27686_25_gram609_left_eq : splitChild? row27686Orientation.signs box27686_25_gram609_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram609_left := by decide +kernel

private def box27686_25_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram609_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram609_right : Option (Grid 12) := box27686_25_gram609_rightRows.map Grid.ofRows
private theorem box27686_25_gram609_right_eq : splitChild? row27686Orientation.signs box27686_25_gram609_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram609_right := by decide +kernel

private def box27686_25_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram609_left.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653635260527632321052732173635232108173217332108793849398735273917321735031a94097403210217390435371a0419731403132709840914087a375a380a3a073a37143717031))).map Grid.toRows)
private def box27686_25_gram610_run0 : Option (Grid 12) := box27686_25_gram610_run0Rows.map Grid.ofRows
private theorem box27686_25_gram610_run0_eq : (box27686_25_gram609_left.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653635260527632321052732173635232108173217332108793849398735273917321735031a94097403210217390435371a0419731403132709840914087a375a380a3a073a37143717031)) = box27686_25_gram610_run0 := by decide +kernel

private def box27686_25_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram610_run0.bind (run row27686Orientation.signs 10 0x61a5a67552732173a65363526052763232105273))).map Grid.toRows)
private def box27686_25_gram610_run32 : Option (Grid 12) := box27686_25_gram610_run32Rows.map Grid.ofRows
private theorem box27686_25_gram610_run32_eq : (box27686_25_gram610_run0.bind (run row27686Orientation.signs 10 0x61a5a67552732173a65363526052763232105273)) = box27686_25_gram610_run32 := by decide +kernel

private theorem box27686_25_gram610_run : box27686_25_gram609_left.bind (run row27686Orientation.signs 42 0x61a5a67552732173a653635260527632321052732173635232108173217332108793849398735273917321735031a94097403210217390435371a0419731403132709840914087a375a380a3a073a37143717031) = box27686_25_gram610_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a67552732173a653635260527632321052732173635232108173217332108793849398735273917321735031a94097403210217390435371a0419731403132709840914087a375a380a3a073a37143717031 box27686_25_gram610_run0_eq (box27686_25_gram610_run32_eq)

private def box27686_25_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram610_run32 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram610_left : Option (Grid 12) := box27686_25_gram610_leftRows.map Grid.ofRows
private theorem box27686_25_gram610_left_eq : splitChild? row27686Orientation.signs box27686_25_gram610_run32 0 0 1 7 (-89510335018366) false = box27686_25_gram610_left := by decide +kernel

private def box27686_25_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram610_run32 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram610_right : Option (Grid 12) := box27686_25_gram610_rightRows.map Grid.ofRows
private theorem box27686_25_gram610_right_eq : splitChild? row27686Orientation.signs box27686_25_gram610_run32 0 0 1 7 (-89510335018366) true = box27686_25_gram610_right := by decide +kernel

private def box27686_25_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram610_left.bind (run row27686Orientation.signs 32 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a04150415031403186213270a9409740914086b961a587a396a375a392a390a3a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210))).map Grid.toRows)
private def box27686_25_gram611_run0 : Option (Grid 12) := box27686_25_gram611_run0Rows.map Grid.ofRows
private theorem box27686_25_gram611_run0_eq : (box27686_25_gram610_left.bind (run row27686Orientation.signs 32 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a04150415031403186213270a9409740914086b961a587a396a375a392a390a3a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210)) = box27686_25_gram611_run0 := by decide +kernel

private def box27686_25_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram611_run0.bind (run row27686Orientation.signs 25 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a041504150314031))).map Grid.toRows)
private def box27686_25_gram611_run32 : Option (Grid 12) := box27686_25_gram611_run32Rows.map Grid.ofRows
private theorem box27686_25_gram611_run32_eq : (box27686_25_gram611_run0.bind (run row27686Orientation.signs 25 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a041504150314031)) = box27686_25_gram611_run32 := by decide +kernel

private theorem box27686_25_gram611_run : box27686_25_gram610_left.bind (run row27686Orientation.signs 57 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a04150415031403186213270a9409740914086b961a587a396a375a392a390a3a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210) = box27686_25_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a04150415031403186213270a9409740914086b961a587a396a375a392a390a3a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210 box27686_25_gram611_run0_eq (box27686_25_gram611_run32_eq)

def box27686_25_gram611 : Tree 12 := .close 57 0x7651769061909740961060a996b898b661a5a675987396739173a6539043769263526052763253719741a04150415031403186213270a9409740914086b961a587a396a375a392a390a3a983a2738273527381732173a073a6539143635275a1a471a3716371537143718741703196103210
private theorem box27686_25_gram611_checked : box27686_25_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram611_run (by decide +kernel)

private def box27686_25_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram610_right.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573a2735273765363526371974186213270a94097409140961086b961a587a38273527381732173a073a65391439043635275a1a471a37153714371703196103210))).map Grid.toRows)
private def box27686_25_gram612_run0 : Option (Grid 12) := box27686_25_gram612_run0Rows.map Grid.ofRows
private theorem box27686_25_gram612_run0_eq : (box27686_25_gram610_right.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573a2735273765363526371974186213270a94097409140961086b961a587a38273527381732173a073a65391439043635275a1a471a37153714371703196103210)) = box27686_25_gram612_run0 := by decide +kernel

private def box27686_25_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram612_run0.bind (run row27686Orientation.signs 8 0x9562965296b8529692a3987396739573))).map Grid.toRows)
private def box27686_25_gram612_run32 : Option (Grid 12) := box27686_25_gram612_run32Rows.map Grid.ofRows
private theorem box27686_25_gram612_run32_eq : (box27686_25_gram612_run0.bind (run row27686Orientation.signs 8 0x9562965296b8529692a3987396739573)) = box27686_25_gram612_run32 := by decide +kernel

private theorem box27686_25_gram612_run : box27686_25_gram610_right.bind (run row27686Orientation.signs 40 0x9562965296b8529692a3987396739573a2735273765363526371974186213270a94097409140961086b961a587a38273527381732173a073a65391439043635275a1a471a37153714371703196103210) = box27686_25_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9562965296b8529692a3987396739573a2735273765363526371974186213270a94097409140961086b961a587a38273527381732173a073a65391439043635275a1a471a37153714371703196103210 box27686_25_gram612_run0_eq (box27686_25_gram612_run32_eq)

def box27686_25_gram612 : Tree 12 := .close 40 0x9562965296b8529692a3987396739573a2735273765363526371974186213270a94097409140961086b961a587a38273527381732173a073a65391439043635275a1a471a37153714371703196103210
private theorem box27686_25_gram612_checked : box27686_25_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram610_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram612_run (by decide +kernel)

def box27686_25_gram610 : Tree 12 := .split 42 0x61a5a67552732173a653635260527632321052732173635232108173217332108793849398735273917321735031a94097403210217390435371a0419731403132709840914087a375a380a3a073a37143717031 1 7 (-89510335018366) box27686_25_gram611 box27686_25_gram612
private theorem box27686_25_gram610_checked : box27686_25_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram610_run box27686_25_gram610_left_eq box27686_25_gram610_right_eq box27686_25_gram611_checked box27686_25_gram612_checked

private def box27686_25_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram609_right.bind (run row27686Orientation.signs 9 0x76326352605252733270a940984080737031))).map Grid.toRows)
private def box27686_25_gram613_run0 : Option (Grid 12) := box27686_25_gram613_run0Rows.map Grid.ofRows
private theorem box27686_25_gram613_run0_eq : (box27686_25_gram609_right.bind (run row27686Orientation.signs 9 0x76326352605252733270a940984080737031)) = box27686_25_gram613_run0 := by decide +kernel

private theorem box27686_25_gram613_run : box27686_25_gram609_right.bind (run row27686Orientation.signs 9 0x76326352605252733270a940984080737031) = box27686_25_gram613_run0 :=
  box27686_25_gram613_run0_eq

private def box27686_25_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram613_run0 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram613_left : Option (Grid 12) := box27686_25_gram613_leftRows.map Grid.ofRows
private theorem box27686_25_gram613_left_eq : splitChild? row27686Orientation.signs box27686_25_gram613_run0 0 0 1 7 (-89510335018366) false = box27686_25_gram613_left := by decide +kernel

private def box27686_25_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram613_run0 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram613_right : Option (Grid 12) := box27686_25_gram613_rightRows.map Grid.ofRows
private theorem box27686_25_gram613_right_eq : splitChild? row27686Orientation.signs box27686_25_gram613_run0 0 0 1 7 (-89510335018366) true = box27686_25_gram613_right := by decide +kernel

private def box27686_25_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram613_left.bind (run row27686Orientation.signs 32 0x945395629652529692a396739573a2735273769263527632547153713270a9409740961061a597a375a392a390a3a983a273a653914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram614_run0 : Option (Grid 12) := box27686_25_gram614_run0Rows.map Grid.ofRows
private theorem box27686_25_gram614_run0_eq : (box27686_25_gram613_left.bind (run row27686Orientation.signs 32 0x945395629652529692a396739573a2735273769263527632547153713270a9409740961061a597a375a392a390a3a983a273a653914375a1a471a3716371537143717031)) = box27686_25_gram614_run0 := by decide +kernel

private def box27686_25_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram614_run0.bind (run row27686Orientation.signs 2 0x94539562))).map Grid.toRows)
private def box27686_25_gram614_run32 : Option (Grid 12) := box27686_25_gram614_run32Rows.map Grid.ofRows
private theorem box27686_25_gram614_run32_eq : (box27686_25_gram614_run0.bind (run row27686Orientation.signs 2 0x94539562)) = box27686_25_gram614_run32 := by decide +kernel

private theorem box27686_25_gram614_run : box27686_25_gram613_left.bind (run row27686Orientation.signs 34 0x945395629652529692a396739573a2735273769263527632547153713270a9409740961061a597a375a392a390a3a983a273a653914375a1a471a3716371537143717031) = box27686_25_gram614_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x945395629652529692a396739573a2735273769263527632547153713270a9409740961061a597a375a392a390a3a983a273a653914375a1a471a3716371537143717031 box27686_25_gram614_run0_eq (box27686_25_gram614_run32_eq)

def box27686_25_gram614 : Tree 12 := .close 34 0x945395629652529692a396739573a2735273769263527632547153713270a9409740961061a597a375a392a390a3a983a273a653914375a1a471a3716371537143717031
private theorem box27686_25_gram614_checked : box27686_25_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram614_run (by decide +kernel)

private def box27686_25_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram613_right.bind (run row27686Orientation.signs 32 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a596a392a39573a27352732173a6536352547153713270a9409740961061a5a67597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram615_run0 : Option (Grid 12) := box27686_25_gram615_run0Rows.map Grid.ofRows
private theorem box27686_25_gram615_run0_eq : (box27686_25_gram613_right.bind (run row27686Orientation.signs 32 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a596a392a39573a27352732173a6536352547153713270a9409740961061a5a67597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031)) = box27686_25_gram615_run0 := by decide +kernel

private def box27686_25_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram615_run0.bind (run row27686Orientation.signs 19 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a5))).map Grid.toRows)
private def box27686_25_gram615_run32 : Option (Grid 12) := box27686_25_gram615_run32Rows.map Grid.ofRows
private theorem box27686_25_gram615_run32_eq : (box27686_25_gram615_run0.bind (run row27686Orientation.signs 19 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a5)) = box27686_25_gram615_run32 := by decide +kernel

private theorem box27686_25_gram615_run : box27686_25_gram613_right.bind (run row27686Orientation.signs 51 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a596a392a39573a27352732173a6536352547153713270a9409740961061a5a67597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031) = box27686_25_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a596a392a39573a27352732173a6536352547153713270a9409740961061a5a67597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031 box27686_25_gram615_run0_eq (box27686_25_gram615_run32_eq)

def box27686_25_gram615 : Tree 12 := .close 51 0x429696a564a5a695a965926592a3a6939673a95376929562965263524271a6219621321061a596a392a39573a27352732173a6536352547153713270a9409740961061a5a67597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_25_gram615_checked : box27686_25_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram615_run (by decide +kernel)

def box27686_25_gram613 : Tree 12 := .split 9 0x76326352605252733270a940984080737031 1 7 (-89510335018366) box27686_25_gram614 box27686_25_gram615
private theorem box27686_25_gram613_checked : box27686_25_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram613_run box27686_25_gram613_left_eq box27686_25_gram613_right_eq box27686_25_gram614_checked box27686_25_gram615_checked

def box27686_25_gram609 : Tree 12 := .split 6 0x8471a04187a375a1a471a371 3 7 (-21638808480306) box27686_25_gram610 box27686_25_gram613
private theorem box27686_25_gram609_checked : box27686_25_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram609_run box27686_25_gram609_left_eq box27686_25_gram609_right_eq box27686_25_gram610_checked box27686_25_gram613_checked

def box27686_25_gram605 : Tree 12 := .split 14 0x63208493605252739831503140313270a073914375a1537143717031 1 10 (129175673960916) box27686_25_gram606 box27686_25_gram609
theorem box27686_25_gram605_checked : box27686_25_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram605_run box27686_25_gram605_left_eq box27686_25_gram605_right_eq box27686_25_gram606_checked box27686_25_gram609_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
