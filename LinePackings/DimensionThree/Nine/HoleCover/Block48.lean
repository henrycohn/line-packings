module

public import LinePackings.DimensionThree.Nine.HoleCover.Data
public import LinePackings.Geometry.Spherical.ProjectiveCubeParts

/-! # Checked cell pairs for the common heptagonal core -/

@[expose] public section
namespace LinePackings.NineHoleCover.Block48
open ProjectiveCube

def parts192 : List Part := [
  ⟨⟨1,(140737488355328,211106232532992),(-281474976710656,-140737488355328)⟩,⟨2,(-140737488355328,0),(-281474976710656,-140737488355328)⟩,8,0x2b5bbff5addfffd6b77feb5bbffffdcefb9dffb9df77fee77ddf77fff5bbee77fee77feb77dceffdcefffee77dcefffff5bbeefaddf77fee77ddffb9df73bff77fff⟩,
  ⟨⟨1,(211106232532992,281474976710656),(-281474976710656,-140737488355328)⟩,⟨2,(-140737488355328,0),(-281474976710656,-140737488355328)⟩,16,0xad6b77ddf5bbeeffd6efbbeefffff5adcefffff5adcefbbee77ffffad6efffff6319ffb18cfffec633ff63bfffb18effd8effd8efbbfffb9df77ddffb1df77dceffdcefbbff73bfffb1df77d8efbbff73beeffdceffdcefbbfffb1df77dceffdcefbbff73bff73beeffdcefbbeefffee77ddf73bff73bfffb9df77ddf73bff73beeffdcefffee77ddf77dcefbbeeffdcefbbff73bff73beefffff5b9dffb9dffaddf77feb77dceffd6efbbfffb9df77dceffdcefbbeefffff5addffaddffad6effd6efffee77ddf73beeffdcefbbeefffee77ddf73bff73beefffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-281474976710656,-140737488355328)⟩,⟨2,(-140737488355328,0),(-140737488355328,0)⟩,1,0x2b⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-140737488355328,-70368744177664)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,13,0x2e77ddf53bff73bff73beefa9dffb9dfffdcefb9dfffdcafbbea77d5f77fee77fff73beefb9dfffdcefbbea77fee77fee77dceffddf53bff73bfffb9df73bfffa9df57ddf53beafb95fffdcefffee77ddf73beefffff73bee77fee77fee77dceffddfffd4efa9dffa9df53bfffa9ceffd4e77fff53bea77ffffb9df77dcefbbeefffff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-70368744177664,0)⟩,⟨2,(-281474976710656,-211106232532992),(-281474976710656,-140737488355328)⟩,11,0x26519df53beefbbfffa8cefb95f77fffffd46328c6ffd4637ffffffea3194637feaffffffa94efa9dffbbea77d4effdcefffff529df57ddf53beafb95ffffffffcce77ddf73bfff98ce77dcefffff319dfffcc673bee77ffff98cefffff739dffbbee77ddffffff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-70368744177664,0)⟩,⟨2,(-211106232532992,-140737488355328),(-281474976710656,-211106232532992)⟩,10,0x2633bee77ddffb9dffb9df77fff318c6fbbe637ddffffe6339dffffe6318df77dcefffff319dffffee77ddf73beeffddf73bee77feefffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-211106232532992,-175921860444160),(-211106232532992,-140737488355328)⟩,9,0x2a3295ff994afffff57d4efabff5295f52bff52bea57ffffabea73bff57fff73beefb9df77fee77fee77dcefbbff77dce77feeffdcefffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-175921860444160,-140737488355328),(-211106232532992,-140737488355328)⟩,14,0x2652bff3295fffcc637ddf73bfff98c677feef99df77fffffd4653beeffcca77ddffffff52bea57fea57d4afffee77ddf73beefffea73bffffd4afa95ffa95f52bfff98df31bff31be637fff73beefb9df77feefb9df77fff32ddf53bfff996efa9dffffe677ccefffe653beaffcca77d5fffccef99dffffee77ddf5bbeefbbff77dce77feeffffffa94637fea31bfffa9df53bfffa8cef99dfffd4e77fff53bea77ffffffea57d4affd4afa95fffdcefbbee77ddfffd4e77dcefffffffccef99dffb9dff99df33bff77fee77ddffb9df73bff77dcefbbee77feeffdceffdcefbbee77ddf77feeffdcefb9dffffff⟩]

set_option maxRecDepth 30000 in
theorem checked192 : parts192.all (Part.check table) = true := by decide +kernel

def group192 : PartGroup table := ⟨parts192,checked192⟩

def parts193 : List Part := [
  ⟨⟨1,(140737488355328,175921860444160),(-35184372088832,0)⟩,⟨2,(-211106232532992,-140737488355328),(-211106232532992,-140737488355328)⟩,8,0x26318df31bff518dffffff318c6f98dff98df31bfffffff3194637feafffe6318df31bff31be637ffffffff⟩,
  ⟨⟨1,(175921860444160,211106232532992),(-70368744177664,0)⟩,⟨2,(-211106232532992,-140737488355328),(-211106232532992,-140737488355328)⟩,11,0x98c652bff3295fffccef99dfffd4e77ffff98df31bff518dfffd4afa95ffa95f52bfffb9df77dcefbbfffa9ceffffff99cefbbff31be637fe637ddffb9df77ffff994efabff518dffabea77d5fffcce77fe637ddf73bff73bfffffff⟩,
  ⟨⟨1,(211106232532992,281474976710656),(-140737488355328,0)⟩,⟨2,(-281474976710656,-140737488355328),(-281474976710656,-140737488355328)⟩,13,0x2631be637fe637cc6fffff318c637cc6ffd4637fffffcc673beefffff3194efabfff98cefffffffcc637cc6ffcc6fbbfff98c677fe677fe677ddffffff328c6ffd4637ffff994633bfffa8c677ffffffe673bee77fff319df77dcefffffffcc6fbbea77fee77fee77ddf53bff73bfffb9df77dcefbbfffb95f77dcafbbff73bfffb9df77dcefffee77ddf53bff73bff73beefa9dffb9dfffdcefb9dfffdcafbbee57ddffb9dfffdcefbbee77ffffb9df77dceffdceffdcefb9dffb9dffffea77d4effd4efbbff53bea77fea77ddfffdcefbbee77ddffffff⟩,
  ⟨⟨1,(140737488355328,281474976710656),(-140737488355328,0)⟩,⟨2,(-281474976710656,-140737488355328),(-140737488355328,0)⟩,8,0x2a3295ff994afffff57d4a57d4affd4afa95ffffeaffd4652bff52bea57ffffabea52bea57fea57d4afffff57fff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-140737488355328,-70368744177664)⟩,⟨2,(-140737488355328,-70368744177664),(-281474976710656,-140737488355328)⟩,11,0x2b5b9dffb9df77feb77ddffaddf73bff5bbeefffff5addffad6efffeb5bbff5addffffee77ddf77dcefbbeefffff5b9df77feb77ddf73bff77fff5addf73bff73bff5bbee77feefffeb5bbff5addfffd6b77feb5bbffffdcefbbee77ddffffeb77dcefb9dffbbffffdcefbbeefb9df77feefb9df77fee77ddffb9df77ddf73bff73beefffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-140737488355328,-70368744177664)⟩,⟨2,(-70368744177664,0),(-281474976710656,-211106232532992)⟩,12,0xb18cffd8c67fff6319ffb1dfffd8efbbec77ddfffdcefbbeefb9df77feeffdcefbbeefb9dfffd8c67feefb1df77feefb9dffb9df77fff73beefbbee77ddf77fff73beefbbee77ddf77fee77fff73beefbbee77fff⟩,
  ⟨⟨1,(175921860444160,211106232532992),(-140737488355328,-105553116266496)⟩,⟨2,(-70368744177664,0),(-281474976710656,-211106232532992)⟩,10,0xb1df77dceffddf73bff73beeffdcefbbeeffdcefbbeefbbff73beefbbff⟩,
  ⟨⟨1,(175921860444160,211106232532992),(-105553116266496,-70368744177664)⟩,⟨2,(-70368744177664,-35184372088832),(-281474976710656,-211106232532992)⟩,14,0x2e77ddf77ddf77dceffdceffdcefbbeeffdcefbbff73beeffdcefbbff73beefbbeefbbee77fee77ddfffdcefbbeefb9df77fff⟩]

set_option maxRecDepth 30000 in
theorem checked193 : parts193.all (Part.check table) = true := by decide +kernel

def group193 : PartGroup table := ⟨parts193,checked193⟩

def parts194 : List Part := [
  ⟨⟨1,(175921860444160,211106232532992),(-105553116266496,-70368744177664)⟩,⟨2,(-35184372088832,0),(-281474976710656,-246290604621824)⟩,12,0xb18efbbee77feeffd8e77fff639dffb1dfffd8cfb9dffb19f77fec67ddf77fff73beefbbee77feeffd8efbbeefbbee77fff63beefb1df77feefb9dffb9df77fff⟩,
  ⟨⟨1,(175921860444160,193514046488576),(-105553116266496,-70368744177664)⟩,⟨2,(-35184372088832,0),(-246290604621824,-211106232532992)⟩,12,0xb18cffd8c67fff6319ffb18cfffff631dffb18efffec63bff63bffffd8b77fec77fec77ddffb19f77ddf77fee77ddf77fee77ddffb1df77dceffddf73bff73bfffb9df77ddf73bffffd8c67fec77fec77ddffb9df77fee77fff⟩,
  ⟨⟨1,(193514046488576,211106232532992),(-105553116266496,-87960930222080)⟩,⟨2,(-35184372088832,0),(-246290604621824,-211106232532992)⟩,7,0xb18cffd8c67fff6319ffb1dfffd8c77fec77fec77ddfffdcefbbeefb9df77ddffbbff⟩,
  ⟨⟨1,(193514046488576,211106232532992),(-87960930222080,-70368744177664)⟩,⟨2,(-35184372088832,0),(-246290604621824,-211106232532992)⟩,15,0xb18cffd8c67fff6319ffb18cfffff6318c67fec77fec633ff63bfffffec63bfffb18c77ddf73bffffd8c77fffffd8b3196cfbbfffffec5ad9f77ddf77ffffb1665b3eeffd6cfbbeefffff62ddffffec67cc677fe677fff633ee77fff633e677ddf77fec67ddffffeb319dfffd6effd6efbbff5bbeb77feb77ddfffdcefbbeefb9df77ffffb16effd8effd8efbbff633eefbbeeffdcefbbfffb16b67ddf77ddfffd8b77fff62ddffb1dfffd8cfb9dffb19f77fec67ddf77fff5bbeefbbeb77ddf77feeffd8efbbee77feefb9dffffe633bff77dceffdcefbbff73beefbbff73beeffdceffdcefbbff73beefbbee77feefffff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-140737488355328,-70368744177664)⟩,⟨2,(-70368744177664,0),(-211106232532992,-140737488355328)⟩,15,0xad6b5adcefbbfffad6efffeb5bbff5bbffffd6b77ddf77d6efbbeefffff5addf77dcefffeb77fff5ad6effd6effd6b77feefffeb73beefb9dffffeb77d6efffffffd6b5bbeb77fee77feb77ddf77fffffd6b5addf77d6efbbfffaddffaddf5bbfffadcefbbff5bbff5bbeeffffffad6e77ddf73bfffffff⟩,
  ⟨⟨1,(140737488355328,211106232532992),(-70368744177664,0)⟩,⟨2,(-140737488355328,-70368744177664),(-281474976710656,-211106232532992)⟩,13,0x98c677cceffddf73bfff98df31bff31be637fff73beefb9dffffe673beeffdcefb9dffbbfff99ceffcc6fbbee77fee77fff33bee77fffffcc631be637fe637cc6ffffff98c637ddf31beeffffff98c637cc6ffcc6f98dffffff319cefb9dfffffff99ceffcceffccefbbff33be677feeffdcefb9dfffdcefb9dffbbee77ddf77feefb9df77ddffb9df77fff73beefbbee77ddf77fff73beefb9dffbbee77dceffddffb9dffffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-140737488355328,-105553116266496),(-211106232532992,-140737488355328)⟩,14,0xad66598dffaddfffccb33bff5bbfffffff5ad6efbbeefaddf5bbff77fffffd6b598dffacc6fffeb73bff5bbfffaccb5bbfff996b77fffffd6673bff339df77fffffd6e73bfffaddfffffffad6b77d6effddf5bbeb77feefffffffcc637ddf73bfff98cefbbee77ffff99df33bfff99ceffcce77fff33be677ffffb9df77dceffddf73beefffe637cc6ffcc6f98dfffdcefbbee77fff32ddff996efffe677ccefffe677cceffdcefffee77ddf73bffffdcefbbeefb9df77ddfffcc6fbbe637ddffb9dff99df33bff77ccef99dffbbff73bfffb9df73bffffdcefb9dffbbee77ddffffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-105553116266496,-70368744177664),(-211106232532992,-140737488355328)⟩,14,0xad6631be637fe637ddfffcc633bff77dceffffff996b77fff32d6efffff339df77fe673beeffffffadcefbbeefb9df77fff5addffbbeb5bbff77fee77ffffacc6f98dff98df31bfffaddf77dceffddf73bfff996b77fff32ddfffccef99dfffccef99dffb9dfffdcefbbee77fffffd6b31bfffad6efffeb599df33bffffd6b77ffff98df77cc6fbbff73bff33be677feefb9df77fee77fffffd6e77dcefffeb77ddf5bbeeffddffffff⟩]

set_option maxRecDepth 30000 in
theorem checked194 : parts194.all (Part.check table) = true := by decide +kernel

def group194 : PartGroup table := ⟨parts194,checked194⟩

def parts195 : List Part := [
  ⟨⟨1,(140737488355328,175921860444160),(-35184372088832,0)⟩,⟨2,(-140737488355328,-70368744177664),(-211106232532992,-140737488355328)⟩,8,0xacc6598dff98df31bfffffff3196b31bfffffe6318df31bff31be637ffffffff⟩,
  ⟨⟨1,(175921860444160,211106232532992),(-70368744177664,0)⟩,⟨2,(-140737488355328,-70368744177664),(-211106232532992,-140737488355328)⟩,13,0x265996673beeffcce77ffff996effccb77fff33be677fffffd6637fe637cc6fffeb31beefb9dffbbee77ddf77fff5addffaddffad6effddffb9df77ffffffe65accef99dffffff5acc6fffeb5addf77ddf5bbeefbbfffffff319df33bff77dcefbbfff98df31bff31be637fff73beefb9df77feefb9df77ffffffff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-70368744177664,-35184372088832),(-281474976710656,-246290604621824)⟩,9,0x99ceffcceffccefbbff33beefbbff73beeffdcefbbeefb9dffbbee77fee77fff⟩,
  ⟨⟨1,(140737488355328,158329674399744),(-70368744177664,-35184372088832)⟩,⟨2,(-70368744177664,-35184372088832),(-246290604621824,-211106232532992)⟩,16,0x98df31bff31be637fff31be637fe637ddffb9df77fe677cceffddf73bff73bfffb9df77ddf77fee77ddf77dcefbbff77fff318df31bff31beefffe632ddf77fe677fe677ddff99df33bff77ffff99cefbbff339df77ffff98c6fbbee77fff339df77fff33be677ffffb9df77dceffddf73beefbbff77dcefbbffffcc6f98dff98df77fee77ddff99df33bff77dceffddfffcc6f98dff98df77fee77ddff99df33bff77ccefbbeeffdcefbbfffb9df77ddf73beefffff73beefbbee77ddf77feefb9df77fff⟩,
  ⟨⟨1,(158329674399744,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-70368744177664,-35184372088832),(-246290604621824,-211106232532992)⟩,13,0x98c6f98dff98df31bffffcc6319df77dcefffff319dfffcc677fe677fffffcc637ddf73bfff99cefb9dffffff318df77dcefffe633beefb9dffffe673bff33bffffccefb9df77ddffbbee77fee77ddffb9df77ddf77dceffddffb9df77ddffb9df77ddf73bff77fff⟩,
  ⟨⟨1,(140737488355328,175921860444160),(-70368744177664,-35184372088832)⟩,⟨2,(-35184372088832,0),(-281474976710656,-246290604621824)⟩,12,0x26618df31bffffccc319dff99dffffff3319f31beefffe6633ee77fffffcc637ddf73bfff98cefbbee77ffff99cefbbff33bffffd8677ddf77fec77fec73bff77fec67ddf77dcefffee77ddf77ddf77fff618df31bfffb18efbbeefbbfffb0cc77fe677fe677ddfffd8e77ffffb19f31beeffd8cfbbff633ee77feefffe637cc6ffcc6fbbff73beeffccefbbeefb9dffbbff73beefbbeefffec77ddf73bff77dcefffff⟩,
  ⟨⟨1,(140737488355328,158329674399744),(-70368744177664,-52776558133248)⟩,⟨2,(-35184372088832,0),(-246290604621824,-211106232532992)⟩,11,0xb18cffd8c67fff6319ffb18cfffff631dffb1dffb18effd8efffff62ddffb1dffb16effd8efffec67ddf77dcefffeb77ddf77dcefbbff77fee77ddffb16effddf63beeffddf73bff73beefffee77ddf77dcefffff⟩,
  ⟨⟨1,(140737488355328,158329674399744),(-52776558133248,-35184372088832)⟩,⟨2,(-35184372088832,-17592186044416),(-246290604621824,-228698418577408)⟩,11,0x98df31bff31be637fff31beefb9dffb9df77fe677ddf77dceffddffb9df77ddffb9df77ddf77fff318df31bff31beefffe633be677feefb9dffffe673beeffccefffe673beeffcceffccefbbfffb9df77ddf73bff77dcefffff⟩]

set_option maxRecDepth 30000 in
theorem checked195 : parts195.all (Part.check table) = true := by decide +kernel

def group195 : PartGroup table := ⟨parts195,checked195⟩

end LinePackings.NineHoleCover.Block48
