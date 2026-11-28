module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram487_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031))).map Grid.toRows)
private def box27686_0_gram503_run0 : Option (Grid 12) := box27686_0_gram503_run0Rows.map Grid.ofRows
private theorem box27686_0_gram503_run0_eq : (box27686_0_gram487_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031)) = box27686_0_gram503_run0 := by decide +kernel

private theorem box27686_0_gram503_run : box27686_0_gram487_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031) = box27686_0_gram503_run0 :=
  box27686_0_gram503_run0_eq

private def box27686_0_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram503_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram503_left : Option (Grid 12) := box27686_0_gram503_leftRows.map Grid.ofRows
private theorem box27686_0_gram503_left_eq : splitChild? row27686Orientation.signs box27686_0_gram503_run0 0 0 1 10 (132586579960203) false = box27686_0_gram503_left := by decide +kernel

private def box27686_0_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram503_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram503_right : Option (Grid 12) := box27686_0_gram503_rightRows.map Grid.ofRows
private theorem box27686_0_gram503_right_eq : splitChild? row27686Orientation.signs box27686_0_gram503_run0 0 0 1 10 (132586579960203) true = box27686_0_gram503_right := by decide +kernel

private def box27686_0_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram503_left.bind (run row27686Orientation.signs 4 0x75a1a471a9419230))).map Grid.toRows)
private def box27686_0_gram504_run0 : Option (Grid 12) := box27686_0_gram504_run0Rows.map Grid.ofRows
private theorem box27686_0_gram504_run0_eq : (box27686_0_gram503_left.bind (run row27686Orientation.signs 4 0x75a1a471a9419230)) = box27686_0_gram504_run0 := by decide +kernel

private theorem box27686_0_gram504_run : box27686_0_gram503_left.bind (run row27686Orientation.signs 4 0x75a1a471a9419230) = box27686_0_gram504_run0 :=
  box27686_0_gram504_run0_eq

private def box27686_0_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram504_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram504_left : Option (Grid 12) := box27686_0_gram504_leftRows.map Grid.ofRows
private theorem box27686_0_gram504_left_eq : splitChild? row27686Orientation.signs box27686_0_gram504_run0 0 0 3 7 (21621661145016) false = box27686_0_gram504_left := by decide +kernel

private def box27686_0_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram504_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram504_right : Option (Grid 12) := box27686_0_gram504_rightRows.map Grid.ofRows
private theorem box27686_0_gram504_right_eq : splitChild? row27686Orientation.signs box27686_0_gram504_run0 0 0 3 7 (21621661145016) true = box27686_0_gram504_right := by decide +kernel

private def box27686_0_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram504_left.bind (run row27686Orientation.signs 32 0x849352732173637298402130321021303210849321739840213032108493217321303210217321309810321084732173807387a140312130321087a321739143a371537143717031))).map Grid.toRows)
private def box27686_0_gram505_run0 : Option (Grid 12) := box27686_0_gram505_run0Rows.map Grid.ofRows
private theorem box27686_0_gram505_run0_eq : (box27686_0_gram504_left.bind (run row27686Orientation.signs 32 0x849352732173637298402130321021303210849321739840213032108493217321303210217321309810321084732173807387a140312130321087a321739143a371537143717031)) = box27686_0_gram505_run0 := by decide +kernel

private def box27686_0_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram505_run0.bind (run row27686Orientation.signs 4 0x8493527321736372))).map Grid.toRows)
private def box27686_0_gram505_run32 : Option (Grid 12) := box27686_0_gram505_run32Rows.map Grid.ofRows
private theorem box27686_0_gram505_run32_eq : (box27686_0_gram505_run0.bind (run row27686Orientation.signs 4 0x8493527321736372)) = box27686_0_gram505_run32 := by decide +kernel

private theorem box27686_0_gram505_run : box27686_0_gram504_left.bind (run row27686Orientation.signs 36 0x849352732173637298402130321021303210849321739840213032108493217321303210217321309810321084732173807387a140312130321087a321739143a371537143717031) = box27686_0_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x849352732173637298402130321021303210849321739840213032108493217321303210217321309810321084732173807387a140312130321087a321739143a371537143717031 box27686_0_gram505_run0_eq (box27686_0_gram505_run32_eq)

private def box27686_0_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram505_run32 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram505_left : Option (Grid 12) := box27686_0_gram505_leftRows.map Grid.ofRows
private theorem box27686_0_gram505_left_eq : splitChild? row27686Orientation.signs box27686_0_gram505_run32 0 0 1 7 (-73098229017058) false = box27686_0_gram505_left := by decide +kernel

private def box27686_0_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram505_run32 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram505_right : Option (Grid 12) := box27686_0_gram505_rightRows.map Grid.ofRows
private theorem box27686_0_gram505_right_eq : splitChild? row27686Orientation.signs box27686_0_gram505_run32 0 0 1 7 (-73098229017058) true = box27686_0_gram505_right := by decide +kernel

private def box27686_0_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram505_left.bind (run row27686Orientation.signs 32 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a98397832173a6539843635284715371a3418621a490a9409840321087a382a38493a9838473a2738273527381732173a073615287a175a1a471a3715371437187417031))).map Grid.toRows)
private def box27686_0_gram506_run0 : Option (Grid 12) := box27686_0_gram506_run0Rows.map Grid.ofRows
private theorem box27686_0_gram506_run0_eq : (box27686_0_gram505_left.bind (run row27686Orientation.signs 32 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a98397832173a6539843635284715371a3418621a490a9409840321087a382a38493a9838473a2738273527381732173a073615287a175a1a471a3715371437187417031)) = box27686_0_gram506_run0 := by decide +kernel

private def box27686_0_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram506_run0.bind (run row27686Orientation.signs 22 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a9839783))).map Grid.toRows)
private def box27686_0_gram506_run32 : Option (Grid 12) := box27686_0_gram506_run32Rows.map Grid.ofRows
private theorem box27686_0_gram506_run32_eq : (box27686_0_gram506_run0.bind (run row27686Orientation.signs 22 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a9839783)) = box27686_0_gram506_run32 := by decide +kernel

private theorem box27686_0_gram506_run : box27686_0_gram505_left.bind (run row27686Orientation.signs 54 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a98397832173a6539843635284715371a3418621a490a9409840321087a382a38493a9838473a2738273527381732173a073615287a175a1a471a3715371437187417031) = box27686_0_gram506_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a98397832173a6539843635284715371a3418621a490a9409840321087a382a38493a9838473a2738273527381732173a073615287a175a1a471a3715371437187417031 box27686_0_gram506_run0_eq (box27686_0_gram506_run32_eq)

def box27686_0_gram506 : Tree 12 := .close 54 0x97639653967263729562763296a1769195719731a6219140321063b996b8b39861a5917498a392a3a98397832173a6539843635284715371a3418621a490a9409840321087a382a38493a9838473a2738273527381732173a073615287a175a1a471a3715371437187417031
private theorem box27686_0_gram506_checked : box27686_0_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram506_run (by decide +kernel)

private def box27686_0_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram505_right.bind (run row27686Orientation.signs 28 0x7691967197619731762196b886a561a591749783857376a298719731a6212130321061a587a3a2732173a65391436352a371537143713210))).map Grid.toRows)
private def box27686_0_gram507_run0 : Option (Grid 12) := box27686_0_gram507_run0Rows.map Grid.ofRows
private theorem box27686_0_gram507_run0_eq : (box27686_0_gram505_right.bind (run row27686Orientation.signs 28 0x7691967197619731762196b886a561a591749783857376a298719731a6212130321061a587a3a2732173a65391436352a371537143713210)) = box27686_0_gram507_run0 := by decide +kernel

private theorem box27686_0_gram507_run : box27686_0_gram505_right.bind (run row27686Orientation.signs 28 0x7691967197619731762196b886a561a591749783857376a298719731a6212130321061a587a3a2732173a65391436352a371537143713210) = box27686_0_gram507_run0 :=
  box27686_0_gram507_run0_eq

def box27686_0_gram507 : Tree 12 := .close 28 0x7691967197619731762196b886a561a591749783857376a298719731a6212130321061a587a3a2732173a65391436352a371537143713210
private theorem box27686_0_gram507_checked : box27686_0_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram507_run (by decide +kernel)

def box27686_0_gram505 : Tree 12 := .split 36 0x849352732173637298402130321021303210849321739840213032108493217321303210217321309810321084732173807387a140312130321087a321739143a371537143717031 1 7 (-73098229017058) box27686_0_gram506 box27686_0_gram507
private theorem box27686_0_gram505_checked : box27686_0_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram505_run box27686_0_gram505_left_eq box27686_0_gram505_right_eq box27686_0_gram506_checked box27686_0_gram507_checked

private def box27686_0_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram504_right.bind (run row27686Orientation.signs 28 0x21732130321021732130321098402130321084932173a94021309810321084732173a073807387a1a3414031213087a39143a37143717031))).map Grid.toRows)
private def box27686_0_gram508_run0 : Option (Grid 12) := box27686_0_gram508_run0Rows.map Grid.ofRows
private theorem box27686_0_gram508_run0_eq : (box27686_0_gram504_right.bind (run row27686Orientation.signs 28 0x21732130321021732130321098402130321084932173a94021309810321084732173a073807387a1a3414031213087a39143a37143717031)) = box27686_0_gram508_run0 := by decide +kernel

private theorem box27686_0_gram508_run : box27686_0_gram504_right.bind (run row27686Orientation.signs 28 0x21732130321021732130321098402130321084932173a94021309810321084732173a073807387a1a3414031213087a39143a37143717031) = box27686_0_gram508_run0 :=
  box27686_0_gram508_run0_eq

private def box27686_0_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram508_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram508_left : Option (Grid 12) := box27686_0_gram508_leftRows.map Grid.ofRows
private theorem box27686_0_gram508_left_eq : splitChild? row27686Orientation.signs box27686_0_gram508_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram508_left := by decide +kernel

private def box27686_0_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram508_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram508_right : Option (Grid 12) := box27686_0_gram508_rightRows.map Grid.ofRows
private theorem box27686_0_gram508_right_eq : splitChild? row27686Orientation.signs box27686_0_gram508_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram508_right := by decide +kernel

private def box27686_0_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram508_left.bind (run row27686Orientation.signs 21 0xa094a0848493a073807380918471a341403184a0a490981091a487a3a983a0739143a471a37143717031))).map Grid.toRows)
private def box27686_0_gram509_run0 : Option (Grid 12) := box27686_0_gram509_run0Rows.map Grid.ofRows
private theorem box27686_0_gram509_run0_eq : (box27686_0_gram508_left.bind (run row27686Orientation.signs 21 0xa094a0848493a073807380918471a341403184a0a490981091a487a3a983a0739143a471a37143717031)) = box27686_0_gram509_run0 := by decide +kernel

private theorem box27686_0_gram509_run : box27686_0_gram508_left.bind (run row27686Orientation.signs 21 0xa094a0848493a073807380918471a341403184a0a490981091a487a3a983a0739143a471a37143717031) = box27686_0_gram509_run0 :=
  box27686_0_gram509_run0_eq

def box27686_0_gram509 : Tree 12 := .close 21 0xa094a0848493a073807380918471a341403184a0a490981091a487a3a983a0739143a471a37143717031
private theorem box27686_0_gram509_checked : box27686_0_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram509_run (by decide +kernel)

private def box27686_0_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram508_right.bind (run row27686Orientation.signs 32 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a2738273527381732173a073615284718741a34150314031a94098402130321084a587a38493857352732173a07387a175a1a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_0_gram510_run0 : Option (Grid 12) := box27686_0_gram510_run0Rows.map Grid.ofRows
private theorem box27686_0_gram510_run0_eq : (box27686_0_gram508_right.bind (run row27686Orientation.signs 32 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a2738273527381732173a073615284718741a34150314031a94098402130321084a587a38493857352732173a07387a175a1a4715471a37153714371703121303210)) = box27686_0_gram510_run0 := by decide +kernel

private def box27686_0_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram510_run0.bind (run row27686Orientation.signs 32 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a273))).map Grid.toRows)
private def box27686_0_gram510_run32 : Option (Grid 12) := box27686_0_gram510_run32Rows.map Grid.ofRows
private theorem box27686_0_gram510_run32_eq : (box27686_0_gram510_run0.bind (run row27686Orientation.signs 32 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a273)) = box27686_0_gram510_run32 := by decide +kernel

private def box27686_0_gram510_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram510_run32.bind (run row27686Orientation.signs 10 0x7651769061907620961061a960a996b861a5a685))).map Grid.toRows)
private def box27686_0_gram510_run64 : Option (Grid 12) := box27686_0_gram510_run64Rows.map Grid.ofRows
private theorem box27686_0_gram510_run64_eq : (box27686_0_gram510_run32.bind (run row27686Orientation.signs 10 0x7651769061907620961061a960a996b861a5a685)) = box27686_0_gram510_run64 := by decide +kernel

private theorem box27686_0_gram510_run : box27686_0_gram508_right.bind (run row27686Orientation.signs 74 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a2738273527381732173a073615284718741a34150314031a94098402130321084a587a38493857352732173a07387a175a1a4715471a37153714371703121303210) = box27686_0_gram510_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a2738273527381732173a073615284718741a34150314031a94098402130321084a587a38493857352732173a07387a175a1a4715471a37153714371703121303210 box27686_0_gram510_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a273 box27686_0_gram510_run32_eq (box27686_0_gram510_run64_eq))

def box27686_0_gram510 : Tree 12 := .close 74 0x7651769061907620961061a960a996b861a5a6859174a9839783a083908398738573a07380739672605287a1809185718741a34150419731a6218621a490a940914021303210917487a392a38493a9839783a2738273527381732173a073615284718741a34150314031a94098402130321084a587a38493857352732173a07387a175a1a4715471a37153714371703121303210
private theorem box27686_0_gram510_checked : box27686_0_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram510_run (by decide +kernel)

def box27686_0_gram508 : Tree 12 := .split 28 0x21732130321021732130321098402130321084932173a94021309810321084732173a073807387a1a3414031213087a39143a37143717031 1 7 (-73098229017058) box27686_0_gram509 box27686_0_gram510
private theorem box27686_0_gram508_checked : box27686_0_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram508_run box27686_0_gram508_left_eq box27686_0_gram508_right_eq box27686_0_gram509_checked box27686_0_gram510_checked

def box27686_0_gram504 : Tree 12 := .split 4 0x75a1a471a9419230 3 7 (21621661145016) box27686_0_gram505 box27686_0_gram508
private theorem box27686_0_gram504_checked : box27686_0_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram504_run box27686_0_gram504_left_eq box27686_0_gram504_right_eq box27686_0_gram505_checked box27686_0_gram508_checked

private def box27686_0_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram503_right.bind (run row27686Orientation.signs 5 0x61a587a175a1a471a941))).map Grid.toRows)
private def box27686_0_gram511_run0 : Option (Grid 12) := box27686_0_gram511_run0Rows.map Grid.ofRows
private theorem box27686_0_gram511_run0_eq : (box27686_0_gram503_right.bind (run row27686Orientation.signs 5 0x61a587a175a1a471a941)) = box27686_0_gram511_run0 := by decide +kernel

private theorem box27686_0_gram511_run : box27686_0_gram503_right.bind (run row27686Orientation.signs 5 0x61a587a175a1a471a941) = box27686_0_gram511_run0 :=
  box27686_0_gram511_run0_eq

private def box27686_0_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram511_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram511_left : Option (Grid 12) := box27686_0_gram511_leftRows.map Grid.ofRows
private theorem box27686_0_gram511_left_eq : splitChild? row27686Orientation.signs box27686_0_gram511_run0 0 0 3 7 (21621661145016) false = box27686_0_gram511_left := by decide +kernel

private def box27686_0_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram511_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram511_right : Option (Grid 12) := box27686_0_gram511_rightRows.map Grid.ofRows
private theorem box27686_0_gram511_right_eq : splitChild? row27686Orientation.signs box27686_0_gram511_run0 0 0 3 7 (21621661145016) true = box27686_0_gram511_right := by decide +kernel

private def box27686_0_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram511_left.bind (run row27686Orientation.signs 30 0x2130321061a5217376a2a6212130321061a5a2732173a62121303210a27321736320321021732130321087a32173a341213032102173607243717031))).map Grid.toRows)
private def box27686_0_gram512_run0 : Option (Grid 12) := box27686_0_gram512_run0Rows.map Grid.ofRows
private theorem box27686_0_gram512_run0_eq : (box27686_0_gram511_left.bind (run row27686Orientation.signs 30 0x2130321061a5217376a2a6212130321061a5a2732173a62121303210a27321736320321021732130321087a32173a341213032102173607243717031)) = box27686_0_gram512_run0 := by decide +kernel

private theorem box27686_0_gram512_run : box27686_0_gram511_left.bind (run row27686Orientation.signs 30 0x2130321061a5217376a2a6212130321061a5a2732173a62121303210a27321736320321021732130321087a32173a341213032102173607243717031) = box27686_0_gram512_run0 :=
  box27686_0_gram512_run0_eq

private def box27686_0_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram512_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram512_left : Option (Grid 12) := box27686_0_gram512_leftRows.map Grid.ofRows
private theorem box27686_0_gram512_left_eq : splitChild? row27686Orientation.signs box27686_0_gram512_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram512_left := by decide +kernel

private def box27686_0_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram512_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram512_right : Option (Grid 12) := box27686_0_gram512_rightRows.map Grid.ofRows
private theorem box27686_0_gram512_right_eq : splitChild? row27686Orientation.signs box27686_0_gram512_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram512_right := by decide +kernel

private def box27686_0_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram512_left.bind (run row27686Orientation.signs 32 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173a073807376a28091a051a34150314031a6219840321084a761a587a38493a2732173807350739853954391438571a4715471a3716371537143717031a6213210))).map Grid.toRows)
private def box27686_0_gram513_run0 : Option (Grid 12) := box27686_0_gram513_run0Rows.map Grid.ofRows
private theorem box27686_0_gram513_run0_eq : (box27686_0_gram512_left.bind (run row27686Orientation.signs 32 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173a073807376a28091a051a34150314031a6219840321084a761a587a38493a2732173807350739853954391438571a4715471a3716371537143717031a6213210)) = box27686_0_gram513_run0 := by decide +kernel

private def box27686_0_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram513_run0.bind (run row27686Orientation.signs 27 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173))).map Grid.toRows)
private def box27686_0_gram513_run32 : Option (Grid 12) := box27686_0_gram513_run32Rows.map Grid.ofRows
private theorem box27686_0_gram513_run32_eq : (box27686_0_gram513_run0.bind (run row27686Orientation.signs 27 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173)) = box27686_0_gram513_run32 := by decide +kernel

private theorem box27686_0_gram513_run : box27686_0_gram512_left.bind (run row27686Orientation.signs 59 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173a073807376a28091a051a34150314031a6219840321084a761a587a38493a2732173807350739853954391438571a4715471a3716371537143717031a6213210) = box27686_0_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173a073807376a28091a051a34150314031a6219840321084a761a587a38493a2732173807350739853954391438571a4715471a3716371537143717031a6213210 box27686_0_gram513_run0_eq (box27686_0_gram513_run32_eq)

def box27686_0_gram513 : Tree 12 := .close 59 0xa283a273a3828261321086b998b661a5a693a9838273217396719741862176216321a9409840974091408430321061a5849382732173a073807376a28091a051a34150314031a6219840321084a761a587a38493a2732173807350739853954391438571a4715471a3716371537143717031a6213210
private theorem box27686_0_gram513_checked : box27686_0_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram513_run (by decide +kernel)

private def box27686_0_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram512_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a2738273217398539543967154715371974197314031a621862176212130321061a587a375a38573a27382732173a073914387a1a3716371537143717031a621))).map Grid.toRows)
private def box27686_0_gram514_run0 : Option (Grid 12) := box27686_0_gram514_run0Rows.map Grid.ofRows
private theorem box27686_0_gram514_run0_eq : (box27686_0_gram512_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a2738273217398539543967154715371974197314031a621862176212130321061a587a375a38573a27382732173a073914387a1a3716371537143717031a621)) = box27686_0_gram514_run0 := by decide +kernel

private def box27686_0_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram514_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5))).map Grid.toRows)
private def box27686_0_gram514_run32 : Option (Grid 12) := box27686_0_gram514_run32Rows.map Grid.ofRows
private theorem box27686_0_gram514_run32_eq : (box27686_0_gram514_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5)) = box27686_0_gram514_run32 := by decide +kernel

private theorem box27686_0_gram514_run : box27686_0_gram512_right.bind (run row27686Orientation.signs 51 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a2738273217398539543967154715371974197314031a621862176212130321061a587a375a38573a27382732173a073914387a1a3716371537143717031a621) = box27686_0_gram514_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a2738273217398539543967154715371974197314031a621862176212130321061a587a375a38573a27382732173a073914387a1a3716371537143717031a621 box27686_0_gram514_run0_eq (box27686_0_gram514_run32_eq)

def box27686_0_gram514 : Tree 12 := .close 51 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a2738273217398539543967154715371974197314031a621862176212130321061a587a375a38573a27382732173a073914387a1a3716371537143717031a621
private theorem box27686_0_gram514_checked : box27686_0_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram514_run (by decide +kernel)

def box27686_0_gram512 : Tree 12 := .split 30 0x2130321061a5217376a2a6212130321061a5a2732173a62121303210a27321736320321021732130321087a32173a341213032102173607243717031 1 7 (-73098229017058) box27686_0_gram513 box27686_0_gram514
private theorem box27686_0_gram512_checked : box27686_0_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram512_run box27686_0_gram512_left_eq box27686_0_gram512_right_eq box27686_0_gram513_checked box27686_0_gram514_checked

private def box27686_0_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram511_right.bind (run row27686Orientation.signs 5 0x21732130321021732130))).map Grid.toRows)
private def box27686_0_gram515_run0 : Option (Grid 12) := box27686_0_gram515_run0Rows.map Grid.ofRows
private theorem box27686_0_gram515_run0_eq : (box27686_0_gram511_right.bind (run row27686Orientation.signs 5 0x21732130321021732130)) = box27686_0_gram515_run0 := by decide +kernel

private theorem box27686_0_gram515_run : box27686_0_gram511_right.bind (run row27686Orientation.signs 5 0x21732130321021732130) = box27686_0_gram515_run0 :=
  box27686_0_gram515_run0_eq

private def box27686_0_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram515_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram515_left : Option (Grid 12) := box27686_0_gram515_leftRows.map Grid.ofRows
private theorem box27686_0_gram515_left_eq : splitChild? row27686Orientation.signs box27686_0_gram515_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram515_left := by decide +kernel

private def box27686_0_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram515_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram515_right : Option (Grid 12) := box27686_0_gram515_rightRows.map Grid.ofRows
private theorem box27686_0_gram515_right_eq : splitChild? row27686Orientation.signs box27686_0_gram515_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram515_right := by decide +kernel

private def box27686_0_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram515_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762161a5827376a2a621984084a761a58793849380739871a621974087a3a2732173a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_0_gram516_run0 : Option (Grid 12) := box27686_0_gram516_run0Rows.map Grid.ofRows
private theorem box27686_0_gram516_run0_eq : (box27686_0_gram515_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762161a5827376a2a621984084a761a58793849380739871a621974087a3a2732173a3419731403132709143a471a37143717031)) = box27686_0_gram516_run0 := by decide +kernel

private theorem box27686_0_gram516_run : box27686_0_gram515_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396718621762161a5827376a2a621984084a761a58793849380739871a621974087a3a2732173a3419731403132709143a471a37143717031) = box27686_0_gram516_run0 :=
  box27686_0_gram516_run0_eq

def box27686_0_gram516 : Tree 12 := .close 32 0x86b996b898b6987396718621762161a5827376a2a621984084a761a58793849380739871a621974087a3a2732173a3419731403132709143a471a37143717031
private theorem box27686_0_gram516_checked : box27686_0_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram516_run (by decide +kernel)

private def box27686_0_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram515_right.bind (run row27686Orientation.signs 32 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a761a587a3a2732173a0738073a6536352a341503140316320321087a3849352732173985395439143607287a175a18571a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_0_gram517_run0 : Option (Grid 12) := box27686_0_gram517_run0Rows.map Grid.ofRows
private theorem box27686_0_gram517_run0_eq : (box27686_0_gram515_right.bind (run row27686Orientation.signs 32 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a761a587a3a2732173a0738073a6536352a341503140316320321087a3849352732173985395439143607287a175a18571a4715471a37153714371703121303210)) = box27686_0_gram517_run0 := by decide +kernel

private def box27686_0_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram517_run0.bind (run row27686Orientation.signs 32 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a7))).map Grid.toRows)
private def box27686_0_gram517_run32 : Option (Grid 12) := box27686_0_gram517_run32Rows.map Grid.ofRows
private theorem box27686_0_gram517_run32_eq : (box27686_0_gram517_run0.bind (run row27686Orientation.signs 32 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a7)) = box27686_0_gram517_run32 := by decide +kernel

private def box27686_0_gram517_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram517_run32.bind (run row27686Orientation.signs 15 0x97657694957497a376a395a375a3a693a983a38296716471547163715371))).map Grid.toRows)
private def box27686_0_gram517_run64 : Option (Grid 12) := box27686_0_gram517_run64Rows.map Grid.ofRows
private theorem box27686_0_gram517_run64_eq : (box27686_0_gram517_run32.bind (run row27686Orientation.signs 15 0x97657694957497a376a395a375a3a693a983a38296716471547163715371)) = box27686_0_gram517_run64 := by decide +kernel

private theorem box27686_0_gram517_run : box27686_0_gram515_right.bind (run row27686Orientation.signs 79 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a761a587a3a2732173a0738073a6536352a341503140316320321087a3849352732173985395439143607287a175a18571a4715471a37153714371703121303210) = box27686_0_gram517_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a761a587a3a2732173a0738073a6536352a341503140316320321087a3849352732173985395439143607287a175a18571a4715471a37153714371703121303210 box27686_0_gram517_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a7 box27686_0_gram517_run32_eq (box27686_0_gram517_run64_eq))

def box27686_0_gram517 : Tree 12 := .close 79 0x97657694957497a376a395a375a3a693a983a382967164715471637153718261762186b998b661a58273217396716451a62186217621a9409840321061a58493a27382732173807376a2a051974150419731a621984091402130321084a761a587a3a2732173a0738073a6536352a341503140316320321087a3849352732173985395439143607287a175a18571a4715471a37153714371703121303210
private theorem box27686_0_gram517_checked : box27686_0_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram517_run (by decide +kernel)

def box27686_0_gram515 : Tree 12 := .split 5 0x21732130321021732130 1 7 (-73098229017058) box27686_0_gram516 box27686_0_gram517
private theorem box27686_0_gram515_checked : box27686_0_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram515_run box27686_0_gram515_left_eq box27686_0_gram515_right_eq box27686_0_gram516_checked box27686_0_gram517_checked

def box27686_0_gram511 : Tree 12 := .split 5 0x61a587a175a1a471a941 3 7 (21621661145016) box27686_0_gram512 box27686_0_gram515
private theorem box27686_0_gram511_checked : box27686_0_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram511_run box27686_0_gram511_left_eq box27686_0_gram511_right_eq box27686_0_gram512_checked box27686_0_gram515_checked

def box27686_0_gram503 : Tree 12 := .split 5 0x95413270a47154717031 1 10 (132586579960203) box27686_0_gram504 box27686_0_gram511
theorem box27686_0_gram503_checked : box27686_0_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram503_run box27686_0_gram503_left_eq box27686_0_gram503_right_eq box27686_0_gram504_checked box27686_0_gram511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
