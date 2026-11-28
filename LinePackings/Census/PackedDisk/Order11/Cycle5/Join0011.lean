module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0044
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0045
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0046
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0047
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0010

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a1760 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0044.g1760 ⟨trivial, trivial, trivial, trivial⟩

theorem a1761 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0044.g1761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1762 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0044.g1762 ⟨a1761, trivial, a1760, trivial⟩

theorem a1763 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1763 ⟨trivial, a1762, trivial⟩

theorem a1764 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0044.g1764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1765 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1765 ⟨trivial, a1764, trivial⟩

theorem a1766 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0044.g1766 ⟨trivial, a1765, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1767 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0044.g1767 ⟨a1766, a1763, trivial, trivial, trivial, trivial, a1759, trivial⟩

theorem a1768 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0044.g1768 ⟨a1767, a1758, trivial, trivial, a1746, trivial⟩

theorem a1769 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0044.g1769 ⟨a1768, a1741, trivial⟩

theorem a1770 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0044.g1770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1771 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0044.g1771 ⟨a1770, trivial, trivial⟩

theorem a1772 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1772 ⟨trivial, a1771, trivial⟩

theorem a1773 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0044.g1773 ⟨a1772, a1769, trivial⟩

theorem a1774 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0044.g1774 ⟨trivial, trivial, trivial⟩

theorem a1775 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0044.g1775 ⟨a1774, trivial⟩

theorem a1776 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0044.g1776 ⟨trivial, a1775, trivial, trivial, trivial⟩

theorem a1777 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0044.g1777 ⟨a1776, trivial⟩

theorem a1778 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0044.g1778 ⟨a1777, trivial⟩

theorem a1779 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1779 ⟨trivial, a1778, trivial⟩

theorem a1780 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0044.g1780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1781 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0044.g1781 ⟨a1780, trivial, trivial, trivial, trivial, trivial⟩

theorem a1782 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0044.g1782 ⟨a1781, a1779, trivial⟩

theorem a1783 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0044.g1783 ⟨trivial, trivial, trivial, trivial⟩

theorem a1784 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0044.g1784 ⟨a1783, trivial⟩

theorem a1785 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1785 ⟨trivial, a1784, trivial⟩

theorem a1786 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0044.g1786 ⟨trivial, trivial, a1785, trivial, trivial, trivial, trivial⟩

theorem a1787 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0044.g1787 ⟨a1786, trivial, trivial⟩

theorem a1788 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0044.g1788 ⟨a1787, trivial, trivial⟩

theorem a1789 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1789 ⟨trivial, a1788, trivial⟩

theorem a1790 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0044.g1790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1791 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0044.g1791 ⟨a1790, trivial, trivial, trivial, trivial, trivial⟩

theorem a1792 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0044.g1792 ⟨a1791, a1789, trivial⟩

theorem a1793 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1793 ⟨trivial, a1792, trivial⟩

theorem a1794 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0044.g1794 ⟨trivial, trivial, trivial, trivial⟩

theorem a1795 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0044.g1795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1796 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0044.g1796 ⟨a1795, trivial, trivial, trivial⟩

theorem a1797 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0044.g1797 ⟨trivial, a1796, trivial⟩

theorem a1798 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0044.g1798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1799 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0044.g1799 ⟨a1798, a1797, trivial, trivial, trivial, a1794, trivial⟩

theorem a1800 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0045.g1800 ⟨a1799, a1793, a1782, trivial⟩

theorem a1801 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0045.g1801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1802 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0045.g1802 ⟨a1801, trivial, trivial⟩

theorem a1803 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0045.g1803 ⟨a1802, trivial⟩

theorem a1804 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1804 ⟨trivial, trivial, trivial, trivial⟩

theorem a1805 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0045.g1805 ⟨a1804, a1803, trivial⟩

theorem a1806 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1806 ⟨trivial, trivial, trivial, trivial⟩

theorem a1807 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1807 ⟨trivial, a1806, trivial⟩

theorem a1808 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0045.g1808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1809 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0045.g1809 ⟨a1808, a1807, trivial, trivial, trivial, trivial⟩

theorem a1810 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0045.g1810 ⟨a1809, a1805, trivial⟩

theorem a1811 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0045.g1811 ⟨trivial, trivial, trivial⟩

theorem a1812 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1812 ⟨trivial, a1811, trivial⟩

theorem a1813 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1813 ⟨trivial, a1812, trivial⟩

theorem a1814 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0045.g1814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1815 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0045.g1815 ⟨a1814, a1813, trivial, trivial⟩

theorem a1816 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0045.g1816 ⟨a1815, trivial, trivial⟩

theorem a1817 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0045.g1817 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1818 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0045.g1818 ⟨a1817, a1816, trivial⟩

theorem a1819 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1819 ⟨trivial, trivial, trivial, trivial⟩

theorem a1820 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0045.g1820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1821 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0045.g1821 ⟨a1820, trivial, trivial, trivial, a1819, trivial⟩

theorem a1822 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0045.g1822 ⟨a1821, a1818, trivial⟩

theorem a1823 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1823 ⟨trivial, a1822, trivial⟩

theorem a1824 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1824 ⟨trivial, trivial, trivial, trivial⟩

theorem a1825 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1825 ⟨trivial, trivial, trivial, trivial⟩

theorem a1826 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1826 ⟨trivial, trivial, trivial, trivial⟩

theorem a1827 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1827 ⟨trivial, a1826, trivial⟩

theorem a1828 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0045.g1828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1829 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0045.g1829 ⟨a1828, a1827, a1825, trivial⟩

theorem a1830 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1830 ⟨trivial, a1829, trivial⟩

theorem a1831 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0045.g1831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1832 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0045.g1832 ⟨a1831, a1830, trivial, trivial, trivial, a1824, trivial⟩

theorem a1833 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0045.g1833 ⟨a1832, a1823, a1810, trivial⟩

theorem a1834 : GoodAt (mkPar 11 5) tab11 [1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0045.g1834 ⟨trivial, trivial, trivial⟩

theorem a1835 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0045.g1835 ⟨a1834, a1833, trivial⟩

theorem a1836 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0045.g1836 ⟨trivial, trivial, trivial⟩

theorem a1837 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0045.g1837 ⟨trivial, a1836, trivial⟩

theorem a1838 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0045.g1838 ⟨trivial, a1837, trivial, trivial⟩

theorem a1839 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0045.g1839 ⟨trivial, trivial, trivial, trivial⟩

theorem a1840 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1840 ⟨trivial, a1839, trivial⟩

theorem a1841 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0046.g1841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1842 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0046.g1842 ⟨a1841, a1840, trivial, a1838, trivial⟩

theorem a1843 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0046.g1843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1844 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0046.g1844 ⟨a1843, trivial, trivial, trivial⟩

theorem a1845 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1845 ⟨trivial, a1844, trivial⟩

theorem a1846 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0046.g1846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1847 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0046.g1847 ⟨a1846, a1845, trivial, trivial⟩

theorem a1848 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0046.g1848 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1849 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0046.g1849 ⟨a1848, a1847, trivial⟩

theorem a1850 : GoodAt (mkPar 11 5) tab11 [1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0046.g1850 ⟨a1849, trivial⟩

theorem a1851 : GoodAt (mkPar 11 5) tab11 [3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0046.g1851 ⟨trivial, a1850, trivial, trivial⟩

theorem a1852 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0046.g1852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1853 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0046.g1853 ⟨a1852, trivial, trivial⟩

theorem a1854 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0046.g1854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1855 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0046.g1855 ⟨a1854, a1853, trivial⟩

theorem a1856 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1856 ⟨trivial, a1855, trivial⟩

theorem a1857 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0046.g1857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1858 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0046.g1858 ⟨a1857, a1856, trivial, trivial⟩

theorem a1859 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0046.g1859 ⟨trivial, trivial, trivial⟩

theorem a1860 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0046.g1860 ⟨trivial, trivial, trivial⟩

theorem a1861 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0046.g1861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1862 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0046.g1862 ⟨a1861, a1860, a1859, trivial⟩

theorem a1863 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1863 ⟨trivial, a1862, trivial⟩

theorem a1864 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0046.g1864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1865 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0046.g1865 ⟨a1864, a1863, trivial, a1858, trivial⟩

theorem a1866 : GoodAt (mkPar 11 5) tab11 [5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1866 ⟨trivial, a1865, trivial⟩

theorem a1867 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0046.g1867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1868 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0046.g1868 ⟨trivial, trivial, trivial, trivial⟩

theorem a1869 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0046.g1869 ⟨trivial, a1868, trivial, trivial⟩

theorem a1870 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1870 ⟨trivial, a1869, trivial⟩

theorem a1871 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0046.g1871 ⟨trivial, a1870, trivial, trivial, trivial⟩

theorem a1872 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0046.g1872 ⟨trivial, trivial, trivial, trivial⟩

theorem a1873 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0046.g1873 ⟨trivial, trivial, trivial, trivial⟩

theorem a1874 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1874 ⟨trivial, a1873, trivial⟩

theorem a1875 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0046.g1875 ⟨trivial, a1874, trivial, trivial⟩

theorem a1876 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0046.g1876 ⟨trivial, trivial, trivial, trivial⟩

theorem a1877 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1877 ⟨trivial, a1876, trivial⟩

theorem a1878 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block0046.g1878 ⟨trivial, a1877, a1875, a1872, trivial⟩

theorem a1879 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0046.g1879 ⟨trivial, a1878, trivial⟩

theorem a1880 : GoodAt (mkPar 11 5) tab11 [0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0047.g1880 ⟨trivial, a1879, trivial, trivial, a1871, trivial⟩

theorem a1881 : GoodAt (mkPar 11 5) tab11 [5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1881 ⟨a1880, trivial⟩

theorem a1882 : GoodAt (mkPar 11 5) tab11 [6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0047.g1882 ⟨trivial, a1881, trivial, trivial, trivial, trivial, a1867, trivial⟩

theorem a1883 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0047.g1883 ⟨a1882, a1866, trivial, a1851, trivial, trivial, a1842, trivial⟩

theorem a1884 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0047.g1884 ⟨a1883, a1835, trivial, trivial, trivial, a1800, trivial⟩

theorem a1885 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0047.g1885 ⟨a1884, a1773, trivial, trivial, a1717, trivial⟩

theorem a1886 : GoodAt (mkPar 11 5) tab11 [0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0047.g1886 ⟨a1885, a1649, trivial⟩

theorem a1887 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0047.g1887 ⟨trivial, trivial, trivial⟩

theorem a1888 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0047.g1888 ⟨trivial, a1887, trivial⟩

theorem a1889 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0047.g1889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1890 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0047.g1890 ⟨a1889, a1888, trivial, trivial⟩

theorem a1891 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0047.g1891 ⟨trivial, a1890, trivial⟩

theorem a1892 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0047.g1892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1893 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0047.g1893 ⟨a1892, a1891, trivial, trivial⟩

theorem a1894 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0047.g1894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1895 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0047.g1895 ⟨a1894, a1893, trivial⟩

theorem a1896 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1896 ⟨a1895, trivial⟩

theorem a1897 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1897 ⟨a1896, trivial⟩

theorem a1898 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1898 ⟨a1897, trivial⟩

theorem a1899 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1899 ⟨a1898, trivial⟩

theorem a1900 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0047.g1900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1901 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0047.g1901 ⟨a1900, trivial, trivial⟩

theorem a1902 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0047.g1902 ⟨trivial, trivial, trivial, trivial⟩

theorem a1903 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0047.g1903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1904 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0047.g1904 ⟨a1903, trivial, trivial, trivial⟩

theorem a1905 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0047.g1905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1906 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0047.g1906 ⟨a1905, trivial, a1904, trivial⟩

theorem a1907 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0047.g1907 ⟨trivial, a1906, trivial⟩

theorem a1908 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0047.g1908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1909 : GoodAt (mkPar 11 5) tab11 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0047.g1909 ⟨a1908, a1907, trivial, trivial⟩

theorem a1910 : GoodAt (mkPar 11 5) tab11 [2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0047.g1910 ⟨a1909, trivial⟩

theorem a1911 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0047.g1911 ⟨trivial, a1910, trivial, a1902, trivial⟩

theorem a1912 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0047.g1912 ⟨a1911, trivial, a1901, trivial⟩

theorem a1913 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0047.g1913 ⟨a1912, trivial, trivial⟩

theorem a1914 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0047.g1914 ⟨a1913, a1899, trivial⟩

theorem a1915 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0047.g1915 ⟨trivial, trivial, trivial⟩

theorem a1916 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0047.g1916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1917 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0047.g1917 ⟨a1916, a1915, trivial, trivial, trivial, trivial⟩

theorem a1918 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0047.g1918 ⟨a1917, trivial, trivial, trivial, trivial⟩

theorem a1919 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0047.g1919 ⟨a1918, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
