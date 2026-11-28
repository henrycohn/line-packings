module

public import LinePackings.DimensionThree.Nine.HoleCover.Data
public import LinePackings.Geometry.Spherical.ProjectiveCubeParts

/-! # Checked cell pairs for the common heptagonal core -/

@[expose] public section
namespace LinePackings.NineHoleCover.Block30
open ProjectiveCube

def parts120 : List Part := [
  ⟨⟨1,(0,17592186044416),(-281474976710656,-263882790666240)⟩,⟨1,(246290604621824,263882790666240),(-105553116266496,-70368744177664)⟩,12,0x2d735bffb5bf6b7ffffdae73bffffdad6fdadffdadfb5bffffed735df6bbfffffff6b5bf6b7ff297fffb5aefb5aefffe52fffffb5adf97e5ffdad6bbff2fcbffffff73beefb9ce77ddfffddf77fee714bffbbeeffca5ffdc52ffff714bffbbff717eefb9dff97e5fb8bffb8bf2fddffffff⟩,
  ⟨⟨1,(0,17592186044416),(-281474976710656,-263882790666240)⟩,⟨1,(263882790666240,281474976710656),(-105553116266496,-70368744177664)⟩,12,0xb5bf6b7ff6b7ed6ffff39fe73ffe73fce7fffee3bbe777ffffb9df6bbeefb5df6bbffffddff9cff39fff39fe73ffff71ddff9dceffcee717ff77fffffdaefbbed77ddffb5ceffdaeffdae717fffb5dffffee73bfffffe73fce7ffca5ffcee717ff77fe7714bffbbfff94bfffdae717fffb5dffb5cef94bfffdaefffe52ffee73beeffca5fffff39fe5f97e7297e5fb8bfffcbf2ffed297e5ffdae2ffff2fcbf717eefbbe5f97fffffff⟩,
  ⟨⟨1,(0,17592186044416),(-263882790666240,-246290604621824)⟩,⟨1,(246290604621824,281474976710656),(-105553116266496,-70368744177664)⟩,13,0xb5bf6b7ff6b7ed6ffff71cff39ffffbbee77fee39fff39fe73ffff739dfffdce77feefffe73fce7ffce7f9cffffdc777fe773bff3b9c5ffddffffff735df77fed77daeffdae717fffb5dffffee73bffffce7f9cfff9cff39ffff9ddf3b9dfffcee297ff77fe7297e5fb8bfffffffb5df77daefb5dfffdae77ca5fffed77fed297e5ffdae2ffffffdce77ddf717eefbbfffffffffdaefb5dffb5ce6b7ffffdaefffed6b7ed6ffed6fdadfffff6b9cd77fffffdad6fdadffdadfb5bffffed73bed77dad77fffffffffb9df739dffbbeefb9cefbbeefb8bf77ddfffddf73bfffffff⟩,
  ⟨⟨1,(17592186044416,35184372088832),(-281474976710656,-246290604621824)⟩,⟨1,(246290604621824,281474976710656),(-105553116266496,-70368744177664)⟩,11,0x2d6fdadffdadfb5bfffdce73beefffff739aefbbfffbbff6b7ed6ffed6fdadfffee77dce39ffffbbeefb9df39fe73ffff77dceffffffb9aefbbff6bbed77fed739dfffdaefffff739dffffff⟩,
  ⟨⟨1,(0,35184372088832),(-246290604621824,-211106232532992)⟩,⟨1,(211106232532992,281474976710656),(-140737488355328,-70368744177664)⟩,15,0x2e73bff77ddf73bed6fdadfffeefb9dfffdadfb5bffb5bf6b7fffb9ce77feefbbee39fe73ffff77ddffffee6bbeefb5df77fff77fed6fdadffdadfb5bfffdce73bff77ddffb8e7ffce7f9cffffdce77fff739dffbbff39fe73ffe73fce7fffee3bbe777ffffb9aefbbed77ddfffddffffff6bbeefb5df77fed739dfffdaeffdae6b7ed6fffffb5dffffee739df77ffffffff73bee77ddf739cefbbfffbbeefffff739df77dce6bbeefffeefbbfffbbff⟩,
  ⟨⟨1,(35184372088832,70368744177664),(-281474976710656,-211106232532992)⟩,⟨1,(211106232532992,281474976710656),(-140737488355328,-70368744177664)⟩,11,0xb9ce77fff77dceffdce77fee73bff77ddf73bed6fdadfffeefb9dffffee77fee73bff77fff⟩,
  ⟨⟨1,(0,70368744177664),(-281474976710656,-211106232532992)⟩,⟨1,(211106232532992,281474976710656),(-70368744177664,0)⟩,12,0x2d6b7ed6ffed6fdadfffff6b9cd77fffffdad6fdadffdadfb5bffffed6bbed6bbfffb5aeffdad77ffffffff6b5bf6b7ff6b7ed6fffffb5aefb5aefffed6bbff6b5ce6b7ffffffffffed6b7ed6ffed6fdadfffff6b5aeffdad73bed6fdadfffffffdad735bffb5bf6b7fffffed6b5bf6b7ff6b7ed6ffffffffffffff⟩,
  ⟨⟨1,(0,70368744177664),(-211106232532992,-140737488355328)⟩,⟨1,(140737488355328,281474976710656),(-140737488355328,0)⟩,14,0xb5df77dae735bffffed77fff6b9adffdadfb5bffffed739dffffed6b7ed6ffed6fdadfffff6b9aeffdaefb5aeffffffffff739df77fee73beefb9ceffddf77fff73bff73bff739dffb9adfb5bfffddf77dcd6ffed6fdadfffee73bfffb9ceffddffffee73bfffb9ceffddffffff735df77fed77ddf6bbee77ffffb9cefffff⟩]

set_option maxRecDepth 30000 in
theorem checked120 : parts120.all (Part.check table) = true := by decide +kernel

def group120 : PartGroup table := ⟨parts120,checked120⟩

def parts121 : List Part := [
  ⟨⟨1,(70368744177664,140737488355328),(-281474976710656,-140737488355328)⟩,⟨1,(140737488355328,281474976710656),(-140737488355328,0)⟩,11,0xb9ceffdcefb5df77fff73bff73beeffdaefb5dffb5ceffdaefffed73bff6bbff6b9adffdadfb5bffffed739aeffffffffee73bff73bee77ddffffee77daefb9df77fff6bbeefb5df735dffb9aefffeefffff739dffffff⟩,
  ⟨⟨1,(0,140737488355328),(-140737488355328,0)⟩,⟨1,(0,281474976710656),(-281474976710656,0)⟩,17,0x2e77dcefbbff73bee139df77ffffbbee73bff6b9dffbbed735bf6b7ffffdaefffff739df77dce77feefbbffffdcefffff73bee77ddf13bfffb9cefbbe277ffffb9ceffdcefffe277c4e0fdc1ffddfffc4e73bff77fe213be1f89df0ffee0fdc1fffffffdc277fe277c4e707ff77fffffdcefb9df77dcefbbfffb9df739dffb9cefffee77fee77ddffffee739dffffffffdce77feefb9ce73bfffbbe277fff7384ef89dfffc4efbbe2738cefbbffffc4efffff73bff13bffffdcefb9dfffdc277c4efffee13beefffee77ddffffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-281474976710656,-140737488355328)⟩,⟨1,(0,140737488355328),(-281474976710656,-140737488355328)⟩,13,0xb9df73beeffdce77fee73bfffb9df77fee77dcefbbee73bff77ddfffdce77fff739dffbbffffdcefb9ceffdce77fff73bff739dffb9dffb9dffffff73bee73beefffee77dcefffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-281474976710656,-140737488355328)⟩,⟨1,(0,140737488355328),(-140737488355328,0)⟩,13,0x2e73bff77ddf725ce47feefffe977d2e47dc8ffdce47ffffffee4bbff725dffffee73bff739dfffdcefb9dffffff725dffb9df4bbfffb9df725dffffee77ddffa5df4b91f723ff723ee47fffffd2e77ddffa52efa3e977d1ffb91f4bbe8fffffffd2efa5ce47feefffe977d2e47dc8ffdce47ffffffff739df77ddffb9df73bee73bfffb9dffbbfffb9ceffdce77ffffffff73bee725dfffddf77fee77dc977fff73bee4bbffffddf4bbe977fe977d2e77ddffffee4bbff4bbe977ffffb9ceffddffffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-281474976710656,-140737488355328)⟩,⟨1,(140737488355328,281474976710656),(-281474976710656,0)⟩,10,0xb9df73bff739dffb9cefffeefb9ceffdce77fff77fff73beefb9dffb9ceffdcefb5df6bbffffdceffdce77fee77daefbbfffb9dffffff73bee77fee77dcefffee77dceffdcefb9dffffff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-140737488355328,0)⟩,⟨1,(0,140737488355328),(-281474976710656,-140737488355328)⟩,16,0xb9df339dffb8ceffdc633bffffddfffcce73bfffb9df77fe6719df73bfff99df73beeffcce77ccefbbe6739dfffcceffffffb8c6ffcc6f98dfffdce77ffffffff33be633bfff98ceffcc6718dff98df31bffffffffb9df739c677ddfffddf73bfffffffffdce77ddffb9df77dce739dffbbeefffee77fee77ddffffff⟩,
  ⟨⟨1,(211106232532992,246290604621824),(-140737488355328,-70368744177664)⟩,⟨1,(0,70368744177664),(-281474976710656,-211106232532992)⟩,15,0xb9cefbbff738cefbbfffbbee77fee33beeffcce73bfffb9c637fff77fe673be677ddf3399ff99dffffff718dff98df31bfffb9ce77ddffffffffdce739dffbbeefffff739ce33bfffbbee77ffffb9dffffff739cefbbeefffff⟩,
  ⟨⟨1,(246290604621824,281474976710656),(-140737488355328,-105553116266496)⟩,⟨1,(0,70368744177664),(-281474976710656,-211106232532992)⟩,15,0x2e73bff739ce77feefbbfffb9cefffee77ddffb9df701df77c0efb9dffffee73bfffb9ceffddffb80efbbff0398cfffee633ff77fe0733ff733ecfb99ffffff739ccfbbeefffff739df77dccfbbee77ffffb9cefffffffdce739dffbbeefffff739ce77feefbbfffb9dffffff⟩]

set_option maxRecDepth 30000 in
theorem checked121 : parts121.all (Part.check table) = true := by decide +kernel

def group121 : PartGroup table := ⟨parts121,checked121⟩

def parts122 : List Part := [
  ⟨⟨1,(246290604621824,263882790666240),(-105553116266496,-70368744177664)⟩,⟨1,(0,35184372088832),(-281474976710656,-246290604621824)⟩,13,0x2677cceffcce718dffffe677fff338c6ffcc6f98dffffe6719df319dfffffff98c6f98dff98df31bffffcc677cc677fff319cc67ffff98ce67d9fffffffffff739df77fee73beefbbee31be637fff77dce77feefffff739dfffdce77feeffdce73bff77ddffb8c6ffd8cffdcc67fff7319ffb9dfffcc6fb3ecfb99f67fee67d9f733fffffee73beefb99f77dceffffffb9cc67feefbbee67dccffdccfbbffffdce77ffffffff⟩,
  ⟨⟨1,(263882790666240,281474976710656),(-105553116266496,-87960930222080)⟩,⟨1,(0,35184372088832),(-281474976710656,-246290604621824)⟩,14,0xb9ceffddf77dc007c00fffee73bfffb9ceffddfffc00f801ff801f003fffb80effc0e7001fffddff81cef801f003fffb9c007fffffffffb8cefbbff339c077ffff99dff99cef80ceffc06733fffffff339c677ddffffffffdce77ddf739ccfbbeefffeefb9dfffffff801f003ff003e007fff039dff81ce003fffbbfff8000f801ffb19ffb9df633ffffc0007d9f67c00fb3ecfffffffcce77fe677fe6701df019dffffff339ceffffff980ef80cefffec67fff339df633ffffcc03399fffd9f67fe633be677fecfb3fffffee73beeffdcefb19ffb98cfffee633ff77fee67ddf77d9f67dccfb3ff733ecfb99fffffffffff⟩,
  ⟨⟨1,(263882790666240,281474976710656),(-87960930222080,-70368744177664)⟩,⟨1,(0,35184372088832),(-281474976710656,-246290604621824)⟩,4,0x98df31bff31be637fff⟩,
  ⟨⟨1,(246290604621824,281474976710656),(-105553116266496,-70368744177664)⟩,⟨1,(0,35184372088832),(-246290604621824,-211106232532992)⟩,11,0x2637cc6ffcc6f98dfffdcefb800f801fffdce77fff739dffbbff7001ff801f003fffb80ef81ceffffffb8cefbbe677ccefffff739dffffffffdcef99ce77fff33bff338c6f98dffffe6739dfffffffb9ce73bff77ddffffff⟩,
  ⟨⟨1,(246290604621824,281474976710656),(-105553116266496,-70368744177664)⟩,⟨1,(35184372088832,70368744177664),(-281474976710656,-211106232532992)⟩,7,0xb9df77ddf718df31bfffb9cefffee73bff77fff⟩,
  ⟨⟨1,(211106232532992,281474976710656),(-140737488355328,-70368744177664)⟩,⟨1,(0,70368744177664),(-211106232532992,-140737488355328)⟩,13,0x2e77dce31bfffb9cefffee77fee77cc6f98dfffdce739dffbbeefffff738cefbbfffbbffffdce77ddf739dffbbeefffff739cefbbfffb9cefffff⟩,
  ⟨⟨1,(211106232532992,281474976710656),(-140737488355328,-70368744177664)⟩,⟨1,(70368744177664,140737488355328),(-281474976710656,-140737488355328)⟩,6,0x2e77ddf739dffb9dffb9df77fff⟩,
  ⟨⟨1,(211106232532992,281474976710656),(-70368744177664,0)⟩,⟨1,(0,140737488355328),(-281474976710656,-140737488355328)⟩,12,0x2673bff33bff338c6ffcc6f98dffffe6738cefffffffcce31bff31be637ffff99c677cc677ffffffe631be637fe637cc6fffff318ceffcc673bffffcc6738c6ffffff98ce31bff31be637fffffffffffff⟩]

set_option maxRecDepth 30000 in
theorem checked122 : parts122.all (Part.check table) = true := by decide +kernel

def group122 : PartGroup table := ⟨parts122,checked122⟩

def parts123 : List Part := [
  ⟨⟨1,(140737488355328,281474976710656),(-140737488355328,0)⟩,⟨1,(0,140737488355328),(-140737488355328,0)⟩,11,0xb8ce77feef99c637cc6fffff339dffffff73bee4bbff725dfffdce77fff739cefbbfffb9cefffee77fffffdcefb9cefffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-140737488355328,0)⟩,⟨1,(140737488355328,281474976710656),(-281474976710656,0)⟩,9,0x2e77dceffdcefb9dfffdc677ccefffee77cce77fe677ffffb9df739dffffee33bee77fff719df73beefffff73bee73bfffffff⟩,
  ⟨⟨1,(0,281474976710656),(-281474976710656,0)⟩,⟨1,(0,281474976710656),(0,281474976710656)⟩,12,0x2d6fdadffdadfb5bfffda977fed4b9dffffed4bbff6a5cefffffffd294fd3f4a7e9ffd29fa7e94fd3ffffff6b7ed6ffed6fdadfffed4b5bf6b7ff6b7ed6ffffffda96b7ed6ffed6fdadfffffffda96b7ed6ffed6fdadffffffb52d6fdadffdadfb5bfffffffffe94a7e9fa53f4ffe94fd3f4a7e9fffffffdadfb5bffb5bf6b7fffb52effda9739adfffffffda977fed4b9adffdadfb5bfffffffffe94a7e9fa53f4ffee4a7e9ffffffb5bf6b7ff6b7ed6ffff6a5adfb5bffb5bf6b7fffffed4b5bf6b7ff6b7ed6fffffffed4b5bf6b7ff6b7ed6ffffffda96b7ed6ffed6fdadffffffffff4a53f4fd29fa7ff4a7e9fa53f4fffffffff⟩,
  ⟨⟨1,(0,281474976710656),(0,281474976710656)⟩,⟨1,(-281474976710656,281474976710656),(-281474976710656,281474976710656)⟩,12,0x2637cc6ffd2637fff309adfffe6135dffffe9309c9fffffffc4217c5f10be2ffd2217c5ffffff31be637fe637cc6fffe6138c6ffdc637fffffcc231be637fe637cc6fffffffcc2718dffb8c6ffffff984637cc6ffcc6f98dfffffffffe210be2f885f17fe217c5f10be2fffffffd29f98df47fe94fcc2423fffa3fff8929f885f17d1ffffe637cc6ffd0637fff3090637fe8fffe6118df31bff418dfffffffa0c2423fffffff1085f17c42f8bff4085f17ffffffff⟩,
  ⟨⟨1,(-281474976710656,-140737488355328),(-281474976710656,0)⟩,⟨2,(-281474976710656,0),(-281474976710656,0)⟩,5,0x85610ffe10fc21fffff⟩,
  ⟨⟨1,(-140737488355328,-70368744177664),(-281474976710656,-140737488355328)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,6,0x21297e5f94bf2ffe52fcbf297e5fffff⟩,
  ⟨⟨1,(-70368744177664,0),(-281474976710656,-211106232532992)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,13,0x2e73bff77dcafbbea77d5f72bfffb9cefffff73bee297ff77fff297e5fb8bff94bf2fca5f97fff97ff739dffbbee77ca5f97ee2ffff2ffff539df53bea77fee53bfffffea53beafa9df57fea717e5ffd5f514bffabfffffea73be52ffff5395f72bff297fffffea297e5ffd452fcbfffcbffb9ceffddf73bee77dc5f97ee2ffff73be52fddffffee739dffbbffffdcefb9df297ff714bffffff297e5f94bf2ffe52fcbf297e5fffe5fffff⟩,
  ⟨⟨1,(-70368744177664,0),(-211106232532992,-140737488355328)⟩,⟨2,(-281474976710656,-211106232532992),(-281474976710656,-211106232532992)⟩,15,0x2e705dffbbff77c2e77c2ef87eefffff705dfffdcef85ce77ffffbbea77d4effdca77fff0a9df5383ffffff705dffffee73bff77dcefa9df53bff729dffffee73bfffffe10b9cefffe1f85df0ffe153bea707ffffc3f0b9cefffe1ffffffb9ceffddf0b9df707eefffffffdcefb9c177feeffdce77ffffb9cefffee77dce77feeffdce77fff73be1739dffffee0bbfffa9df53bff729dfffc2a77d4e2fcbffffff73be1738bf77ffffffee717ff77dca77feefa9df514bfffcbffb9ce77fe5fffffffdcefb9df705dffbbff739dffffffffc212fc3f097e1ffc25f87e12fc3ffffff⟩]

set_option maxRecDepth 30000 in
theorem checked123 : parts123.all (Part.check table) = true := by decide +kernel

def group123 : PartGroup table := ⟨parts123,checked123⟩

end LinePackings.NineHoleCover.Block30
