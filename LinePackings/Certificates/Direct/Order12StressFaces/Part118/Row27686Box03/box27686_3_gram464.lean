module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram463_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_3_gram464_run0 : Option (Grid 12) := box27686_3_gram464_run0Rows.map Grid.ofRows
private theorem box27686_3_gram464_run0_eq : (box27686_3_gram463_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_3_gram464_run0 := by decide +kernel

private theorem box27686_3_gram464_run : box27686_3_gram463_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_3_gram464_run0 :=
  box27686_3_gram464_run0_eq

private def box27686_3_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram464_run0 0 0 1 7 (-38880622799190) false).map Grid.toRows)
private def box27686_3_gram464_left : Option (Grid 12) := box27686_3_gram464_leftRows.map Grid.ofRows
private theorem box27686_3_gram464_left_eq : splitChild? row27686Orientation.signs box27686_3_gram464_run0 0 0 1 7 (-38880622799190) false = box27686_3_gram464_left := by decide +kernel

private def box27686_3_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram464_run0 0 0 1 7 (-38880622799190) true).map Grid.toRows)
private def box27686_3_gram464_right : Option (Grid 12) := box27686_3_gram464_rightRows.map Grid.ofRows
private theorem box27686_3_gram464_right_eq : splitChild? row27686Orientation.signs box27686_3_gram464_run0 0 0 1 7 (-38880622799190) true = box27686_3_gram464_right := by decide +kernel

private def box27686_3_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram464_left.bind (run row27686Orientation.signs 14 0x81a7a18471848174847187418490984084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_3_gram465_run0 : Option (Grid 12) := box27686_3_gram465_run0Rows.map Grid.ofRows
private theorem box27686_3_gram465_run0_eq : (box27686_3_gram464_left.bind (run row27686Orientation.signs 14 0x81a7a18471848174847187418490984084a78493807387a1a4717031)) = box27686_3_gram465_run0 := by decide +kernel

private theorem box27686_3_gram465_run : box27686_3_gram464_left.bind (run row27686Orientation.signs 14 0x81a7a18471848174847187418490984084a78493807387a1a4717031) = box27686_3_gram465_run0 :=
  box27686_3_gram465_run0_eq

def box27686_3_gram465 : Tree 12 := .close 14 0x81a7a18471848174847187418490984084a78493807387a1a4717031
private theorem box27686_3_gram465_checked : box27686_3_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram465_run (by decide +kernel)

private def box27686_3_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram464_right.bind (run row27686Orientation.signs 12 0x213032102130321021732130321021732130321021738471))).map Grid.toRows)
private def box27686_3_gram466_run0 : Option (Grid 12) := box27686_3_gram466_run0Rows.map Grid.ofRows
private theorem box27686_3_gram466_run0_eq : (box27686_3_gram464_right.bind (run row27686Orientation.signs 12 0x213032102130321021732130321021732130321021738471)) = box27686_3_gram466_run0 := by decide +kernel

private theorem box27686_3_gram466_run : box27686_3_gram464_right.bind (run row27686Orientation.signs 12 0x213032102130321021732130321021732130321021738471) = box27686_3_gram466_run0 :=
  box27686_3_gram466_run0_eq

private def box27686_3_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram466_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram466_left : Option (Grid 12) := box27686_3_gram466_leftRows.map Grid.ofRows
private theorem box27686_3_gram466_left_eq : splitChild? row27686Orientation.signs box27686_3_gram466_run0 0 0 1 10 (38880622799189) false = box27686_3_gram466_left := by decide +kernel

private def box27686_3_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram466_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram466_right : Option (Grid 12) := box27686_3_gram466_rightRows.map Grid.ofRows
private theorem box27686_3_gram466_right_eq : splitChild? row27686Orientation.signs box27686_3_gram466_run0 0 0 1 10 (38880622799189) true = box27686_3_gram466_right := by decide +kernel

private def box27686_3_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram466_left.bind (run row27686Orientation.signs 9 0x63727653637284a77653637287a175a1a471))).map Grid.toRows)
private def box27686_3_gram467_run0 : Option (Grid 12) := box27686_3_gram467_run0Rows.map Grid.ofRows
private theorem box27686_3_gram467_run0_eq : (box27686_3_gram466_left.bind (run row27686Orientation.signs 9 0x63727653637284a77653637287a175a1a471)) = box27686_3_gram467_run0 := by decide +kernel

private theorem box27686_3_gram467_run : box27686_3_gram466_left.bind (run row27686Orientation.signs 9 0x63727653637284a77653637287a175a1a471) = box27686_3_gram467_run0 :=
  box27686_3_gram467_run0_eq

private def box27686_3_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram467_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram467_left : Option (Grid 12) := box27686_3_gram467_leftRows.map Grid.ofRows
private theorem box27686_3_gram467_left_eq : splitChild? row27686Orientation.signs box27686_3_gram467_run0 0 0 3 7 (71240777592911) false = box27686_3_gram467_left := by decide +kernel

private def box27686_3_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram467_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram467_right : Option (Grid 12) := box27686_3_gram467_rightRows.map Grid.ofRows
private theorem box27686_3_gram467_right_eq : splitChild? row27686Orientation.signs box27686_3_gram467_run0 0 0 3 7 (71240777592911) true = box27686_3_gram467_right := by decide +kernel

private def box27686_3_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram467_left.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a481408163718541849098402130632032106187b184b783b18381738073765363726072703287a184a154a140818490984021303210b3a881732173807376537032a3717031))).map Grid.toRows)
private def box27686_3_gram468_run0 : Option (Grid 12) := box27686_3_gram468_run0Rows.map Grid.ofRows
private theorem box27686_3_gram468_run0_eq : (box27686_3_gram467_left.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a481408163718541849098402130632032106187b184b783b18381738073765363726072703287a184a154a140818490984021303210b3a881732173807376537032a3717031)) = box27686_3_gram468_run0 := by decide +kernel

private def box27686_3_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram468_run0.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a48140816371))).map Grid.toRows)
private def box27686_3_gram468_run32 : Option (Grid 12) := box27686_3_gram468_run32Rows.map Grid.ofRows
private theorem box27686_3_gram468_run32_eq : (box27686_3_gram468_run0.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a48140816371)) = box27686_3_gram468_run32 := by decide +kernel

private def box27686_3_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram468_run32.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673))).map Grid.toRows)
private def box27686_3_gram468_run64 : Option (Grid 12) := box27686_3_gram468_run64Rows.map Grid.ofRows
private theorem box27686_3_gram468_run64_eq : (box27686_3_gram468_run32.bind (run row27686Orientation.signs 32 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673)) = box27686_3_gram468_run64 := by decide +kernel

private def box27686_3_gram468_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram468_run64.bind (run row27686Orientation.signs 12 0xb065b094b593b493b083b563956396535043b48284726372))).map Grid.toRows)
private def box27686_3_gram468_run96 : Option (Grid 12) := box27686_3_gram468_run96Rows.map Grid.ofRows
private theorem box27686_3_gram468_run96_eq : (box27686_3_gram468_run64.bind (run row27686Orientation.signs 12 0xb065b094b593b493b083b563956396535043b48284726372)) = box27686_3_gram468_run96 := by decide +kernel

private theorem box27686_3_gram468_run : box27686_3_gram467_left.bind (run row27686Orientation.signs 108 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a481408163718541849098402130632032106187b184b783b18381738073765363726072703287a184a154a140818490984021303210b3a881732173807376537032a3717031) = box27686_3_gram468_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a481408163718541849098402130632032106187b184b783b18381738073765363726072703287a184a154a140818490984021303210b3a881732173807376537032a3717031 box27686_3_gram468_run0_eq (run_from_eq row27686Orientation.signs 32 44 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a48140816371 box27686_3_gram468_run32_eq (run_from_eq row27686Orientation.signs 32 12 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673 box27686_3_gram468_run64_eq (box27686_3_gram468_run96_eq)))

def box27686_3_gram468 : Tree 12 := .close 108 0xb065b094b593b493b083b563956396535043b4828472637243726072b362635276324081827142515241703153214321502121306320321096b863874387428732872187608782b6b58652867194957491749783b2838673957385738273527363727632637184909180984021303210b3a8ba87618782b69783b283867382738173807363727632703287a184a154a1b781a481408163718541849098402130632032106187b184b783b18381738073765363726072703287a184a154a140818490984021303210b3a881732173807376537032a3717031
private theorem box27686_3_gram468_checked : box27686_3_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram468_run (by decide +kernel)

private def box27686_3_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram467_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a48140818490984086402130321064a581738073a6537653637254a1a481408184909840765384a1a48140818490213084a7637287a1408184903210b3a8b78381732173807376536072a3717031))).map Grid.toRows)
private def box27686_3_gram469_run0 : Option (Grid 12) := box27686_3_gram469_run0Rows.map Grid.ofRows
private theorem box27686_3_gram469_run0_eq : (box27686_3_gram467_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a48140818490984086402130321064a581738073a6537653637254a1a481408184909840765384a1a48140818490213084a7637287a1408184903210b3a8b78381732173807376536072a3717031)) = box27686_3_gram469_run0 := by decide +kernel

private def box27686_3_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram469_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a481408184909840864021303210))).map Grid.toRows)
private def box27686_3_gram469_run32 : Option (Grid 12) := box27686_3_gram469_run32Rows.map Grid.ofRows
private theorem box27686_3_gram469_run32_eq : (box27686_3_gram469_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a481408184909840864021303210)) = box27686_3_gram469_run32 := by decide +kernel

private def box27686_3_gram469_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram469_run32.bind (run row27686Orientation.signs 26 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a6536372))).map Grid.toRows)
private def box27686_3_gram469_run64 : Option (Grid 12) := box27686_3_gram469_run64Rows.map Grid.ofRows
private theorem box27686_3_gram469_run64_eq : (box27686_3_gram469_run32.bind (run row27686Orientation.signs 26 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a6536372)) = box27686_3_gram469_run64 := by decide +kernel

private theorem box27686_3_gram469_run : box27686_3_gram467_right.bind (run row27686Orientation.signs 90 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a48140818490984086402130321064a581738073a6537653637254a1a481408184909840765384a1a48140818490213084a7637287a1408184903210b3a8b78381732173807376536072a3717031) = box27686_3_gram469_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a48140818490984086402130321064a581738073a6537653637254a1a481408184909840765384a1a48140818490213084a7637287a1408184903210b3a8b78381732173807376536072a3717031 box27686_3_gram469_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a481408184909840864021303210 box27686_3_gram469_run32_eq (box27686_3_gram469_run64_eq))

def box27686_3_gram469 : Tree 12 := .close 90 0x31203287218782b6b2768193867363727632b7816387b1846372763287a1637186406187608764a5917481939783b183a65363727632645184909180321063b996b8618763727632984086402130321063b996b864a591749783a6537653637287a184a154a1a48140818490984086402130321064a581738073a6537653637254a1a481408184909840765384a1a48140818490213084a7637287a1408184903210b3a8b78381732173807376536072a3717031
private theorem box27686_3_gram469_checked : box27686_3_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram469_run (by decide +kernel)

def box27686_3_gram467 : Tree 12 := .split 9 0x63727653637284a77653637287a175a1a471 3 7 (71240777592911) box27686_3_gram468 box27686_3_gram469
private theorem box27686_3_gram467_checked : box27686_3_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram466_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram467_run box27686_3_gram467_left_eq box27686_3_gram467_right_eq box27686_3_gram468_checked box27686_3_gram469_checked

private def box27686_3_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram466_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_3_gram470_run0 : Option (Grid 12) := box27686_3_gram470_run0Rows.map Grid.ofRows
private theorem box27686_3_gram470_run0_eq : (box27686_3_gram466_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_3_gram470_run0 := by decide +kernel

private theorem box27686_3_gram470_run : box27686_3_gram466_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_3_gram470_run0 :=
  box27686_3_gram470_run0_eq

private def box27686_3_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram470_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram470_left : Option (Grid 12) := box27686_3_gram470_leftRows.map Grid.ofRows
private theorem box27686_3_gram470_left_eq : splitChild? row27686Orientation.signs box27686_3_gram470_run0 0 0 3 7 (71240777592911) false = box27686_3_gram470_left := by decide +kernel

private def box27686_3_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram470_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram470_right : Option (Grid 12) := box27686_3_gram470_rightRows.map Grid.ofRows
private theorem box27686_3_gram470_right_eq : splitChild? row27686Orientation.signs box27686_3_gram470_run0 0 0 3 7 (71240777592911) true = box27686_3_gram470_right := by decide +kernel

private def box27686_3_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram470_left.bind (run row27686Orientation.signs 15 0x321091749783827391809830213032108073703287a12130321081732173))).map Grid.toRows)
private def box27686_3_gram471_run0 : Option (Grid 12) := box27686_3_gram471_run0Rows.map Grid.ofRows
private theorem box27686_3_gram471_run0_eq : (box27686_3_gram470_left.bind (run row27686Orientation.signs 15 0x321091749783827391809830213032108073703287a12130321081732173)) = box27686_3_gram471_run0 := by decide +kernel

private theorem box27686_3_gram471_run : box27686_3_gram470_left.bind (run row27686Orientation.signs 15 0x321091749783827391809830213032108073703287a12130321081732173) = box27686_3_gram471_run0 :=
  box27686_3_gram471_run0_eq

private def box27686_3_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram471_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram471_left : Option (Grid 12) := box27686_3_gram471_leftRows.map Grid.ofRows
private theorem box27686_3_gram471_left_eq : splitChild? row27686Orientation.signs box27686_3_gram471_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram471_left := by decide +kernel

private def box27686_3_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram471_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram471_right : Option (Grid 12) := box27686_3_gram471_rightRows.map Grid.ofRows
private theorem box27686_3_gram471_right_eq : splitChild? row27686Orientation.signs box27686_3_gram471_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram471_right := by decide +kernel

private def box27686_3_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram471_left.bind (run row27686Orientation.signs 22 0xa198a974917481939783a4819871973184909180981084a79174a98397838173807387a19871a471a3717031))).map Grid.toRows)
private def box27686_3_gram472_run0 : Option (Grid 12) := box27686_3_gram472_run0Rows.map Grid.ofRows
private theorem box27686_3_gram472_run0_eq : (box27686_3_gram471_left.bind (run row27686Orientation.signs 22 0xa198a974917481939783a4819871973184909180981084a79174a98397838173807387a19871a471a3717031)) = box27686_3_gram472_run0 := by decide +kernel

private theorem box27686_3_gram472_run : box27686_3_gram471_left.bind (run row27686Orientation.signs 22 0xa198a974917481939783a4819871973184909180981084a79174a98397838173807387a19871a471a3717031) = box27686_3_gram472_run0 :=
  box27686_3_gram472_run0_eq

def box27686_3_gram472 : Tree 12 := .close 22 0xa198a974917481939783a4819871973184909180981084a79174a98397838173807387a19871a471a3717031
private theorem box27686_3_gram472_checked : box27686_3_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram471_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram472_run (by decide +kernel)

private def box27686_3_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram471_right.bind (run row27686Orientation.signs 32 0x805385625362865286717621321063a882b6528686a561a5a6858265b283857382735273a65376538672635287a185715371213063203210b3a85273817321737653607275a1a371537170316320))).map Grid.toRows)
private def box27686_3_gram473_run0 : Option (Grid 12) := box27686_3_gram473_run0Rows.map Grid.ofRows
private theorem box27686_3_gram473_run0_eq : (box27686_3_gram471_right.bind (run row27686Orientation.signs 32 0x805385625362865286717621321063a882b6528686a561a5a6858265b283857382735273a65376538672635287a185715371213063203210b3a85273817321737653607275a1a371537170316320)) = box27686_3_gram473_run0 := by decide +kernel

private def box27686_3_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram473_run0.bind (run row27686Orientation.signs 7 0x8053856253628652867176213210))).map Grid.toRows)
private def box27686_3_gram473_run32 : Option (Grid 12) := box27686_3_gram473_run32Rows.map Grid.ofRows
private theorem box27686_3_gram473_run32_eq : (box27686_3_gram473_run0.bind (run row27686Orientation.signs 7 0x8053856253628652867176213210)) = box27686_3_gram473_run32 := by decide +kernel

private theorem box27686_3_gram473_run : box27686_3_gram471_right.bind (run row27686Orientation.signs 39 0x805385625362865286717621321063a882b6528686a561a5a6858265b283857382735273a65376538672635287a185715371213063203210b3a85273817321737653607275a1a371537170316320) = box27686_3_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x805385625362865286717621321063a882b6528686a561a5a6858265b283857382735273a65376538672635287a185715371213063203210b3a85273817321737653607275a1a371537170316320 box27686_3_gram473_run0_eq (box27686_3_gram473_run32_eq)

def box27686_3_gram473 : Tree 12 := .close 39 0x805385625362865286717621321063a882b6528686a561a5a6858265b283857382735273a65376538672635287a185715371213063203210b3a85273817321737653607275a1a371537170316320
private theorem box27686_3_gram473_checked : box27686_3_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram471_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram473_run (by decide +kernel)

def box27686_3_gram471 : Tree 12 := .split 15 0x321091749783827391809830213032108073703287a12130321081732173 1 7 (-27048756216819) box27686_3_gram472 box27686_3_gram473
private theorem box27686_3_gram471_checked : box27686_3_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram471_run box27686_3_gram471_left_eq box27686_3_gram471_right_eq box27686_3_gram472_checked box27686_3_gram473_checked

private def box27686_3_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram470_right.bind (run row27686Orientation.signs 3 0x978398308073))).map Grid.toRows)
private def box27686_3_gram474_run0 : Option (Grid 12) := box27686_3_gram474_run0Rows.map Grid.ofRows
private theorem box27686_3_gram474_run0_eq : (box27686_3_gram470_right.bind (run row27686Orientation.signs 3 0x978398308073)) = box27686_3_gram474_run0 := by decide +kernel

private theorem box27686_3_gram474_run : box27686_3_gram470_right.bind (run row27686Orientation.signs 3 0x978398308073) = box27686_3_gram474_run0 :=
  box27686_3_gram474_run0_eq

private def box27686_3_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram474_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram474_left : Option (Grid 12) := box27686_3_gram474_leftRows.map Grid.ofRows
private theorem box27686_3_gram474_left_eq : splitChild? row27686Orientation.signs box27686_3_gram474_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram474_left := by decide +kernel

private def box27686_3_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram474_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram474_right : Option (Grid 12) := box27686_3_gram474_rightRows.map Grid.ofRows
private theorem box27686_3_gram474_right_eq : splitChild? row27686Orientation.signs box27686_3_gram474_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram474_right := by decide +kernel

private def box27686_3_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram474_left.bind (run row27686Orientation.signs 16 0x987197417194917497839183817387a198719731918091748173807387a17031))).map Grid.toRows)
private def box27686_3_gram475_run0 : Option (Grid 12) := box27686_3_gram475_run0Rows.map Grid.ofRows
private theorem box27686_3_gram475_run0_eq : (box27686_3_gram474_left.bind (run row27686Orientation.signs 16 0x987197417194917497839183817387a198719731918091748173807387a17031)) = box27686_3_gram475_run0 := by decide +kernel

private theorem box27686_3_gram475_run : box27686_3_gram474_left.bind (run row27686Orientation.signs 16 0x987197417194917497839183817387a198719731918091748173807387a17031) = box27686_3_gram475_run0 :=
  box27686_3_gram475_run0_eq

def box27686_3_gram475 : Tree 12 := .close 16 0x987197417194917497839183817387a198719731918091748173807387a17031
private theorem box27686_3_gram475_checked : box27686_3_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram475_run (by decide +kernel)

private def box27686_3_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram474_right.bind (run row27686Orientation.signs 32 0x706260817651618760876175763263a886a561a5a68585738073a6538672635285716320827352738173607287a132107653537121306320321081732173607275a1a3717031))).map Grid.toRows)
private def box27686_3_gram476_run0 : Option (Grid 12) := box27686_3_gram476_run0Rows.map Grid.ofRows
private theorem box27686_3_gram476_run0_eq : (box27686_3_gram474_right.bind (run row27686Orientation.signs 32 0x706260817651618760876175763263a886a561a5a68585738073a6538672635285716320827352738173607287a132107653537121306320321081732173607275a1a3717031)) = box27686_3_gram476_run0 := by decide +kernel

private def box27686_3_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram476_run0.bind (run row27686Orientation.signs 3 0x706260817651))).map Grid.toRows)
private def box27686_3_gram476_run32 : Option (Grid 12) := box27686_3_gram476_run32Rows.map Grid.ofRows
private theorem box27686_3_gram476_run32_eq : (box27686_3_gram476_run0.bind (run row27686Orientation.signs 3 0x706260817651)) = box27686_3_gram476_run32 := by decide +kernel

private theorem box27686_3_gram476_run : box27686_3_gram474_right.bind (run row27686Orientation.signs 35 0x706260817651618760876175763263a886a561a5a68585738073a6538672635285716320827352738173607287a132107653537121306320321081732173607275a1a3717031) = box27686_3_gram476_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x706260817651618760876175763263a886a561a5a68585738073a6538672635285716320827352738173607287a132107653537121306320321081732173607275a1a3717031 box27686_3_gram476_run0_eq (box27686_3_gram476_run32_eq)

def box27686_3_gram476 : Tree 12 := .close 35 0x706260817651618760876175763263a886a561a5a68585738073a6538672635285716320827352738173607287a132107653537121306320321081732173607275a1a3717031
private theorem box27686_3_gram476_checked : box27686_3_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram474_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram476_run (by decide +kernel)

def box27686_3_gram474 : Tree 12 := .split 3 0x978398308073 1 7 (-27048756216819) box27686_3_gram475 box27686_3_gram476
private theorem box27686_3_gram474_checked : box27686_3_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram474_run box27686_3_gram474_left_eq box27686_3_gram474_right_eq box27686_3_gram475_checked box27686_3_gram476_checked

def box27686_3_gram470 : Tree 12 := .split 1 0x75a1 3 7 (71240777592911) box27686_3_gram471 box27686_3_gram474
private theorem box27686_3_gram470_checked : box27686_3_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram470_run box27686_3_gram470_left_eq box27686_3_gram470_right_eq box27686_3_gram471_checked box27686_3_gram474_checked

def box27686_3_gram466 : Tree 12 := .split 12 0x213032102130321021732130321021732130321021738471 1 10 (38880622799189) box27686_3_gram467 box27686_3_gram470
private theorem box27686_3_gram466_checked : box27686_3_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram466_run box27686_3_gram466_left_eq box27686_3_gram466_right_eq box27686_3_gram467_checked box27686_3_gram470_checked

def box27686_3_gram464 : Tree 12 := .split 2 0x98308073 1 7 (-38880622799190) box27686_3_gram465 box27686_3_gram466
theorem box27686_3_gram464_checked : box27686_3_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram464_run box27686_3_gram464_left_eq box27686_3_gram464_right_eq box27686_3_gram465_checked box27686_3_gram466_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
