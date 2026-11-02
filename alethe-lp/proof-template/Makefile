# Checks a proof that `carcara translate lambdapi -o <dir> -n <size>` wrote as a
# package, one lambdapi process per module, as many at once as `make -j N` allows.
# A segment depends only on `definitions` and on the `axioms` of the segments
# before it, so once those are compiled every segment is checked in parallel.
#
# The modules require the `alethe` package: install it (`make -C alethe-lp install`
# in carcara), or point ALETHE at carcara's alethe-lp directory, already built.

MAKEFLAGS += -r

LPO_MK := lpo.mk

LP := $(wildcard *.lp)
LPO := $(LP:%=%o)

ALETHE ?=
LP_OPTIONS = -c -v 0 -w $(if $(ALETHE),--map-dir=alethe:$(ALETHE))

.PHONY: default
default: $(LPO)

%.lpo: %.lp
	@echo lambdapi check $< ...
	@lambdapi check $(LP_OPTIONS) $<

-include $(LPO_MK)

$(LPO_MK): $(LP)
	@echo create/update $@ ...
	@lambdapi depend $(LP) > $@

.PHONY: clean
clean:
	-rm -f *.lpo $(LPO_MK)
