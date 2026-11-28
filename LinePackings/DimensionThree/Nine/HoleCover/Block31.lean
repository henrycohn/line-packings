module

public import LinePackings.DimensionThree.Nine.HoleCover.Data
public import LinePackings.Geometry.Spherical.ProjectiveCubeParts

/-! # Checked cell pairs for the common heptagonal core -/

@[expose] public section
namespace LinePackings.NineHoleCover.Block31
open ProjectiveCube

def parts124 : List Part := [
  ⟨⟨1,(-70368744177664,0),(-211106232532992,-140737488355328)⟩,⟨2,(-281474976710656,-211106232532992),(-211106232532992,-140737488355328)⟩,12,0x2a5382efffea73be172bfffffea77d4e73bfffffe1505df0ffea0b95ff87fffffff5294afa95ff854afffff57d4e77d4afa95ffffeaffc2a0a95ff87ff57fffffd4a77d4effdca77fff5382efffea73be172bfffffea77d4e717ffffffffa94e73bfffabea77d5ffa94afa95ff854afffff57d4a57ddf52be5fffeafffffffc2a097e1ffd412fc3ffffff⟩,
  ⟨⟨1,(-70368744177664,0),(-211106232532992,-140737488355328)⟩,⟨2,(-211106232532992,-140737488355328),(-281474976710656,-140737488355328)⟩,12,0xb82effddf5382efffff73bea77fff085df0fddf5383ffffff73be177fff539df0bbfffabea77d5ff854177c3ffabfffb9df705dffbbff739dfffc2e0fddf0bbe1fb83ffffffffdcefb9df53bff729dffffee73bfffa9df57dcaffd4e0bbfffabea77d5fffdcefb9df705dffbbff739dffffffffc212fc3f097e1ffc25f87e12fc3ffffff73bee77c2effddffb9df739dffbbfff85c1fbbe12fc3f707fffffff⟩,
  ⟨⟨1,(-140737488355328,0),(-281474976710656,-140737488355328)⟩,⟨2,(-281474976710656,-140737488355328),(-140737488355328,0)⟩,8,0xa94afa95ff854afffff57d4a57d4affd4af97fffabff0a8a5f97ff57fff⟩,
  ⟨⟨1,(-140737488355328,0),(-281474976710656,-140737488355328)⟩,⟨2,(-140737488355328,0),(-281474976710656,0)⟩,14,0x2b5addffbbe15addffffee0bbfffaddf5addffbbe15addffffee0bbffffd6efb9ceffddfffc2b77c25f87ee0ffffffdce77feef85ce77ffffffee717ff77dce77feefaddf717eeffcbffb9c5ffffff84a5f97e52fcbff94bf2fca5f97fffffff⟩,
  ⟨⟨1,(-140737488355328,0),(-140737488355328,0)⟩,⟨2,(-281474976710656,0),(-281474976710656,0)⟩,20,0x2b0856b77fff0fc2ef87ff0ac2ef87ff0ad6efffe1f85df0fffff87e173bee0fddfffc3ffffe1ffc2a0a95ff87ff57fe1f84210a95ff87ee0ffea0bbe1fffff0fc2e77dcefffe1ffc2a0a95ff87ff57fe1f842ef87eef85df0fdc1fffff0fffff87e10bbe1fbbe1739dfffc3f707ffffc3ff8541505df0ffea0b95ff87ffffc3ffa82a0a95ff87ff57fe1fffff0fc21707eef85df0fddfffc3f0bbe1ffc21739dfffc3f707ff0a9df5383ffffe1f85df0fffff87e173bee0fddfffc3ffffe1fffff0ffff⟩,
  ⟨⟨1,(-281474976710656,0),(-281474976710656,0)⟩,⟨2,(-281474976710656,0),(0,281474976710656)⟩,5,0x2b5fd4affd6bfa95fffc2b5fd4afffff⟩,
  ⟨⟨1,(-281474976710656,0),(-281474976710656,0)⟩,⟨2,(0,281474976710656),(-281474976710656,281474976710656)⟩,12,0x85abffc3f5fd6bffdabfb57ff85abfffebfad7fffc210fd7f5afffffd8cfac2c67d6177c3ffffe1fffec67d6c67d6effd8cfaddfffc2c67d6effffffffe1633eb087fffffff⟩,
  ⟨⟨1,(-281474976710656,0),(0,281474976710656)⟩,⟨2,(-281474976710656,281474976710656),(-281474976710656,281474976710656)⟩,8,0x2217c21fafeb5ffe1ffc42fb19f5843fffc3fffc42fad7f52bff0ffe217d610ffe10fc21fffe1fffff⟩]

set_option maxRecDepth 30000 in
theorem checked124 : parts124.all (Part.check table) = true := by decide +kernel

def group124 : PartGroup table := ⟨parts124,checked124⟩

def parts125 : List Part := [
  ⟨⟨1,(0,70368744177664),(-281474976710656,-140737488355328)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,14,0xb9ceffddf73bee57ddffbbff73bee77fff73bee77d4effddffbbea77d5f72bff53beafa9df57fff739dffffee77dcefb95f77feefffff73bee73bff77fff539cefffea73bee57ddffffea77d4e77ffffa9ca77feefa9df53bff729dffffff529df57dcaffd4e73bfffabea77d5ffffff539cefffea72beefa9df57dcaffffffffee73bff73bff739dffbbee77dcefb9ceffddffb9cefffff77fee77dce77feefffffffdcefbbee73bff739dffffee73bfffa9df53bff729dfffd4efa9cefb95f77ffffa9df539cefffffffdcefb9ceffdce77ffffffff⟩,
  ⟨⟨1,(70368744177664,140737488355328),(-281474976710656,-140737488355328)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,9,0xb9df73bff73bff73bee77ddffb9dfffdcefb9dfffd4efa9dffb9dffa9df53bff53bea77ffffb9df73bffffdcefb9dffbbee77dca77fee77fff739dffffff⟩,
  ⟨⟨1,(0,140737488355328),(-281474976710656,-140737488355328)⟩,⟨2,(-281474976710656,-140737488355328),(-140737488355328,0)⟩,8,0xa94afa95ffa95f52bffffd5f5295f52bff52bea57ffffabff5295f52bff52bea57ffffabea52bea57fea57d4afffff57fff⟩,
  ⟨⟨1,(0,140737488355328),(-281474976710656,-140737488355328)⟩,⟨2,(-140737488355328,0),(-281474976710656,0)⟩,12,0x2b5addffaddffad6effddffb9df73bfffaddf73bff77d6efb9dffbbff73beefffee77ddf77dcefb9dffbbfffad6effddf5addffbbff77d6efb9dffbbeb77dce77feeffdce77ffffb9cefffff73bee77dceffddffffff⟩,
  ⟨⟨1,(0,35184372088832),(-140737488355328,-105553116266496)⟩,⟨2,(-281474976710656,-211106232532992),(-281474976710656,-211106232532992)⟩,13,0xb9df73bee739dffbbff77fee73bffffdceffdcefb9ceffddffb9cefffee77ddf707eef85df0fddffb9cefffff739dfffd4efa9dffb94efffea707ff505df0ffff53bea707fffffee77dcefb83f77feefffff739dffbbee77d4efa9dffb94efffff77ffffb9ce77feefffff⟩,
  ⟨⟨1,(0,35184372088832),(-105553116266496,-70368744177664)⟩,⟨2,(-281474976710656,-246290604621824),(-281474976710656,-246290604621824)⟩,9,0x2e77dce77ddffbbff739dfffc2ef87ee0ffe1739dfffc3f0bbe1fffee0fddf707eefffff⟩,
  ⟨⟨1,(0,17592186044416),(-105553116266496,-70368744177664)⟩,⟨2,(-281474976710656,-246290604621824),(-246290604621824,-211106232532992)⟩,12,0x210a9df57fe1f85df0ffe152bff0fc2ef87ffffc3f0b9df707eefffe1ffc2a0a9df53bfff87ff5054affc3ffffe1f842ef87ee0ffe1739dfffc3f707ffffc3fffdcef87eefa95f77c3f707fffb9df7295f77feefffe1fb9df77c3ffa9cef87ff5295f52bff0ffff539dffa9ca57ddffffff0fdc1fbbee0fddffb9cefffe1fffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-105553116266496,-87960930222080)⟩,⟨2,(-281474976710656,-246290604621824),(-246290604621824,-211106232532992)⟩,9,0x2e77dcefb9ceffddffbbff77dca77feefa9df539cefffff53bea77ffffb9cefffff⟩]

set_option maxRecDepth 30000 in
theorem checked125 : parts125.all (Part.check table) = true := by decide +kernel

def group125 : PartGroup table := ⟨parts125,checked125⟩

def parts126 : List Part := [
  ⟨⟨1,(17592186044416,35184372088832),(-87960930222080,-70368744177664)⟩,⟨2,(-281474976710656,-246290604621824),(-246290604621824,-211106232532992)⟩,15,0xb9cafbbff77d4afbbea57d4afffeeffdce77fff53beafb95ffa9c1ffd5f53beafffee77dcefb83f77feefffea57d4affd4afa95fffdce77feefb83f77d4afbbe1fb83fffdcefb82effddfffffffb9cafbbff77d4afbbea57d4afffee73bfffffff73bee77dce77feeffddfffd4e729dffbbfffa94afbbea57d4affffffa9df53bfffa94efa9dffb94efffea73be1ffd4a57ddf0ffff53bea705dffffffffd4a57d4affd4afa95ffffff5394efa9dffbbfffa94afbbea57d4affffffffee77dcefbbff77dcefb9df707eeffddffbbee77dcefbbff77dcef87eefa9df57ddf0fdc1fffee77dc177feefffff739df77ffffb9df739dffbbfffffff⟩,
  ⟨⟨1,(0,35184372088832),(-105553116266496,-70368744177664)⟩,⟨2,(-246290604621824,-211106232532992),(-281474976710656,-211106232532992)⟩,15,0xb9df73bee73bff77feeffddf73bee77ddffbbee77dcefb83f77feeffddf729dffbbee0fddf5383fffdcefa9dffffee73bffffdcefb9df77ffffb9cefffff73bee73bff77fff0b9df707eefffe1f85df0ffe10bbe1fbbe177c3f707ffffc3f0bbe1fffee77c3f77dcefb83f77feef87ee0ffffffdcefbbee77dc1fbbff739dffffff⟩,
  ⟨⟨1,(35184372088832,70368744177664),(-140737488355328,-70368744177664)⟩,⟨2,(-281474976710656,-211106232532992),(-281474976710656,-211106232532992)⟩,12,0xb9df77dcefb9ceffddffbbff73bff73bee77ddffbbee739dffbbff77dca77feefa9df53bff729dffffee77fff73bee77ddffffee73bffffdcefbbee73bff77fff⟩,
  ⟨⟨1,(0,35184372088832),(-140737488355328,-105553116266496)⟩,⟨2,(-281474976710656,-211106232532992),(-211106232532992,-140737488355328)⟩,11,0x2a53bea739dffffea77d4efffea73bee77d4effddfffd4a77d5f77d4efabea77d5ffffff53bea7395f77ffffffff529cefa95f77fff57d4efabff5295f52bff52bea57ffffabea52beefa95f52bffffd5ffffff⟩,
  ⟨⟨1,(0,35184372088832),(-105553116266496,-70368744177664)⟩,⟨2,(-281474976710656,-211106232532992),(-211106232532992,-140737488355328)⟩,17,0xa94e77d4efabeeffddf539cefffff73bea77fff53beafa9df57fea73be1ffd5f53beafffee77dcefb83f77feefffea73bea77feefb9df0fddf5383fffdcefa9dfffffffb9cafbbff77d4e77ffffffea539cafbbfffabea77d5ffa94efabee57fea707ff57d4efabffffd5f539cafbbfffabfffffea73bee77d4effddfffd4e57ddf53beafa9df57ffffffea085caffc3f0bbe1ffd4177c3ffffe1ffd41505caffc3ffabff0ffff5383f77d4e0ffff73bea77fff0ffea5383ffabea77d5ff87fffffff5294afa95ffa95f52bffffd5f5295f52bff52bea57ffffabff5054affc3ffabea52bea57fe1ffd5ffffff⟩,
  ⟨⟨1,(35184372088832,70368744177664),(-140737488355328,-70368744177664)⟩,⟨2,(-281474976710656,-211106232532992),(-211106232532992,-140737488355328)⟩,12,0x2a53bea739dffffea77d4efffea73bee77d4effddfffd4a77d5f77d4efabee57fffffd4efa9ce77ffffffff529ca57ddfffd5f53beaffd4a57d4affd4afa95ffffeafa9ca57ddfffd5ffffff539df77d4efa9dffb9dffffea53beafb95ffa9df57d4efabfffffff⟩,
  ⟨⟨1,(0,70368744177664),(-140737488355328,-70368744177664)⟩,⟨2,(-211106232532992,-140737488355328),(-281474976710656,-211106232532992)⟩,11,0x2e73bff77dcefb9ceffddffbbff739dfffdce77feefb9df707eeffddffbbee77dce77feeffddf0bbe1fbbe177c3f707fffb9df707eefffff739dffffee77dce77feefffff⟩,
  ⟨⟨1,(0,35184372088832),(-140737488355328,-105553116266496)⟩,⟨2,(-211106232532992,-140737488355328),(-211106232532992,-140737488355328)⟩,11,0xa95f77d4afbbff77d4e73bffffdcefa9dfffd4afa95ffa95f52bfffb9df739dffbbfffa94efa9dffbbea77d4effdca77ffffffee77d4afbbff77d4e77fffffdcefb9df73bff77fff539df52beefffeafa9df57fea52bea57fea57d4afffff57d4e77d4afbbfffabfffb9df739dffbbff77dcefb94effddffbbee57ddf53beafb95fffdce77ffffb9df739dffbbfffffff⟩]

set_option maxRecDepth 30000 in
theorem checked126 : parts126.all (Part.check table) = true := by decide +kernel

def group126 : PartGroup table := ⟨parts126,checked126⟩

def parts127 : List Part := [
  ⟨⟨1,(0,17592186044416),(-105553116266496,-70368744177664)⟩,⟨2,(-211106232532992,-175921860444160),(-211106232532992,-175921860444160)⟩,12,0x210a9df57fe1f85df0ffea0bbe1fffff0fc2e77dc1fbbfff87ff0a82e57fe1ffd5ff87e10bbe1fbbe177c3f707ffffc3fffdcef87eefa9dffb94efffe1fb9df0ffea707ff57d4efabff0fdcefb9dffbbe1fffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-105553116266496,-87960930222080)⟩,⟨2,(-211106232532992,-175921860444160),(-211106232532992,-175921860444160)⟩,7,0x2e77dcefa9dffbbff77d4efabeefa9df57d4efabfffb9cefffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-87960930222080,-70368744177664)⟩,⟨2,(-211106232532992,-175921860444160),(-211106232532992,-175921860444160)⟩,15,0x2a77d5f77d4efabee57fff73bff539ca77feefffff73bea77fff539cafbbfffabea77d5ffa94efabee57fe1ffd5f5382efffeafffee73bff77dc1fbbee77c3f77fee73bfffffea739dffbbea77fee77fea77d5f77c3f707ff5383fffdcefa9dfffffffb95f77d4efabeeffddf539cefffffffdce77feefb9df739ceffddffbbff77fff5395f77d4efabeefffeafa9df57fea53beafa9df57fea72beef87ff57d4efabffffd5f539df53beafbbfffabfffb9df739dffbbff77dcefbbee77dc1fbbff77feefb9df53bff77d4afbbe1fbbea707fffb9df53bffffdce77ffffb9df739dffbbfffffff⟩,
  ⟨⟨1,(0,35184372088832),(-105553116266496,-70368744177664)⟩,⟨2,(-211106232532992,-175921860444160),(-175921860444160,-140737488355328)⟩,8,0x2a52bea57fea57d4afffff57d4a57d4affd4afa95ffffeaffd4152bff0ffeafa94afa95ff87ff57fff⟩,
  ⟨⟨1,(0,35184372088832),(-105553116266496,-70368744177664)⟩,⟨2,(-175921860444160,-140737488355328),(-211106232532992,-175921860444160)⟩,18,0x2e77dcefbbff77dce73bff77feefb9ceffddf73bee0fddffbbff77fee73bffffddf739ceffddffbbee77ddf73bee52beeffddffbbff77fee73bfffb9df739ceffddffbbff77dce77feef87eefb9df707eeffddf0fdc1fffee77dcefffff739dfffdcefbbea77d4effddffbbea57ddf52bea57fff73bfffb9df73bfffa9df5383fffd4efa9dfffc3f707ff52bea57fe1fb9ceffddf0ffff705dffbbea57ddf0bbff77ffffb9df739dffbbffffdcefb9ce77feeffddffffee739dffbbffffdcefb9ceffddfffc2e77dc1fbbfff87e177c3ff842ef87eef85df0fdc1fffff0fc2ef87fffb9df0fddf73bee0fddffbbe1fb83ffffff⟩,
  ⟨⟨1,(0,17592186044416),(-105553116266496,-70368744177664)⟩,⟨2,(-175921860444160,-140737488355328),(-175921860444160,-140737488355328)⟩,13,0x854affc3f0856efa9dfffc3f0bbe1ffc2a707ff57fe1f85ce77fff0fffff87ff5054153bea77fff0ffea0a95ff87ffffc3fffd4afa95ff87ee53bff77c3f77d4efabee57fe1fb83fffdcefb9ceffddfffc3ffa94e77c3ffa94afbbe1fffea77d4efffe1fffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-105553116266496,-87960930222080)⟩,⟨2,(-175921860444160,-140737488355328),(-175921860444160,-140737488355328)⟩,10,0x2a57d4affd4afa95fffdce77feefb9ceffddf73bee57ddffbbff73bffffd4a77d4effdceffd4efa9ce77ffffa9df53bfffffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-87960930222080,-70368744177664)⟩,⟨2,(-175921860444160,-158329674399744),(-175921860444160,-140737488355328)⟩,17,0x2a529df53bff729dfffd4e73beefffea73bea77d5f77ffffa9df53bfffffea52bea57fea57d4affffffa9ce77fff539df52beeffffffa94e77d4effddf73bea57ddffbbea77fee53bfffffea53beafb95ffa9ce77fff57d4efabfffffea77d4e73bfffffea52bea57fe1fb83ffa9cefbbe1fffee73bff77d4efffe1ffd4a52beef87ff57d4efabff0ffff539df0bbfffa94efabeef85caffffffffff5295f52bff52bea57fffffd4a77d4effddf53bea77fee53bfffffea52bea57fea57d4affffffffff⟩]

set_option maxRecDepth 30000 in
theorem checked127 : parts127.all (Part.check table) = true := by decide +kernel

def group127 : PartGroup table := ⟨parts127,checked127⟩

end LinePackings.NineHoleCover.Block31
